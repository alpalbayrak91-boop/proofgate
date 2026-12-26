# SPDX-License-Identifier: MIT
"""Pure-Python stdlib LRAT (RUP/RAT/DEL) proof checker for ProofGate.

Fail-closed, zero external dependencies, zero runtime assertions.
Enforces:
- Strict DIMACS CNF parsing with variable range guard (1 <= |lit| <= num_vars)
- Trailing zero terminator on every CNF clause and LRAT step
- Monotone LRAT clause IDs and use-after-delete rejection
- Optional trusted-policy pure-RUP enforcement (rejects negative/RAT hints)
- Optional trusted-policy exact add-step count verification
- Mandatory derivation of the empty clause
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import stat
import sys
from pathlib import Path
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple, Union

DEFAULT_MAX_LRAT_FILE_BYTES: int = 64 * 1024 * 1024
MAX_LRAT_CLAUSE_ID: int = 268_435_455
MAX_EXTENSION_VAR: int = 10_000_000
LRAT_TRUST_BOUNDARY_NOTE: str = (
    "LRAT verification proves ONLY that the bound DIMACS CNF (cnf_sha256) is "
    "unsatisfiable; it does NOT prove faithful semantic encoding of any external "
    "mathematical claim. Without independent semantic encoding verification, "
    "qed_accept_allowed remains false."
)

_FORBIDDEN_LINE_BREAK_ORDS: Tuple[int, ...] = (
    0x0000,
    0x000B,
    0x000C,
    0x001C,
    0x001D,
    0x001E,
    0x0085,
    0x2028,
    0x2029,
)


def _split_strict_lines(text: str, prefix: str) -> Tuple[Optional[List[str]], Optional[str]]:
    """Split on LF (with optional CRLF) while rejecting bare CR/NEL/FF/VT comment smuggling."""
    for code in _FORBIDDEN_LINE_BREAK_ORDS:
        if chr(code) in text:
            return None, f"{prefix}_FORBIDDEN_CONTROL_CHAR:u+{code:04x}"
    normalized = text.replace("\r\n", "\n")
    if "\r" in normalized:
        return None, f"{prefix}_BARE_CR_FORBIDDEN"
    return normalized.split("\n"), None


def _split_ascii_tokens(line: str, prefix: str, line_no: int) -> Tuple[Optional[List[str]], Optional[str]]:
    """Split active non-comment line strictly on ASCII space/tab only."""
    for ch in line:
        o = ord(ch)
        if o > 127 or (ch.isspace() and ch not in (" ", "\t")):
            return None, f"{prefix}_NON_ASCII_WHITESPACE_OR_TOKEN:line={line_no},u+{o:04x}"
    return line.split(), None


def _parse_ascii_int(tok: str) -> Optional[int]:
    """Parse strict canonical ASCII integer token (-?[0-9]+), rejecting '+', '-0', and Unicode digits."""
    if not tok:
        return None
    if tok[0] == "+":
        return None
    start = 1 if tok[0] == "-" else 0
    if start == len(tok):
        return None
    all_zero = True
    for ch in tok[start:]:
        if not ("0" <= ch <= "9"):
            return None
        if ch != "0":
            all_zero = False
    if start == 1 and all_zero:
        return None
    return int(tok, 10)


def parse_dimacs_cnf(cnf_text: str) -> Tuple[Optional[Dict[str, Any]], Optional[str]]:
    """Parse a DIMACS CNF string strictly (fail-closed)."""
    num_vars: Optional[int] = None
    num_clauses: Optional[int] = None
    clauses: Dict[int, Tuple[int, ...]] = {}
    current: List[int] = []
    cid = 0

    cnf_lines, line_err = _split_strict_lines(cnf_text, "CNF")
    if line_err is not None or cnf_lines is None:
        return None, line_err or "CNF_LINE_SPLIT_FAILED"

    for line_no, raw_line in enumerate(cnf_lines, start=1):
        line = raw_line.strip(" \t")
        if not line or line.startswith("c"):
            continue
        toks_line, tok_err = _split_ascii_tokens(line, "CNF", line_no)
        if tok_err is not None or toks_line is None:
            return None, tok_err or "CNF_TOKEN_SPLIT_FAILED"
        if toks_line[0] == "p":
            if num_vars is not None:
                return None, "CNF_DUPLICATE_HEADER"
            if len(toks_line) != 4 or toks_line[1] != "cnf":
                return None, "CNF_MALFORMED_HEADER"
            nv_parsed = _parse_ascii_int(toks_line[2])
            nc_parsed = _parse_ascii_int(toks_line[3])
            if nv_parsed is None or nc_parsed is None:
                return None, "CNF_NON_INT_HEADER"
            num_vars = nv_parsed
            num_clauses = nc_parsed
            if num_vars < 0 or num_clauses < 0:
                return None, "CNF_NEGATIVE_HEADER"
            if num_vars > MAX_LRAT_CLAUSE_ID or num_clauses > MAX_LRAT_CLAUSE_ID:
                return None, f"CNF_HEADER_LIMIT_EXCEEDED:nv={num_vars},nc={num_clauses}"
            continue
        if num_vars is None:
            return None, "CNF_CLAUSE_BEFORE_HEADER"
        for tok in toks_line:
            lit_parsed = _parse_ascii_int(tok)
            if lit_parsed is None:
                return None, f"CNF_NON_INT_TOKEN:{tok}"
            lit = lit_parsed
            if lit == 0:
                cid += 1
                clauses[cid] = tuple(current)
                current = []
            else:
                if not (1 <= abs(lit) <= num_vars):
                    return None, f"CNF_LITERAL_OUT_OF_RANGE:{lit}:nv={num_vars}"
                current.append(lit)

    if num_vars is None or num_clauses is None:
        return None, "CNF_MISSING_HEADER"
    if current:
        return None, "CNF_UNTERMINATED_CLAUSE"
    if len(clauses) != num_clauses:
        return None, f"CNF_CLAUSE_COUNT_MISMATCH:declared={num_clauses},actual={len(clauses)}"

    return {
        "num_vars": num_vars,
        "num_clauses": num_clauses,
        "clauses": clauses,
    }, None


def _check_rup(
    clause: Tuple[int, ...],
    hints: List[int],
    active: Dict[int, Tuple[int, ...]],
    step_id: int,
) -> Optional[str]:
    """Verify a single RUP derivation step against active clauses."""
    for h in hints:
        if h <= 0:
            return f"LRAT_NON_POSITIVE_RUP_HINT:step={step_id},hint={h}"
        if active.get(h) is None:
            return f"LRAT_USE_AFTER_DELETE_OR_UNKNOWN_CLAUSE:step={step_id},hint={h}"

    # Assume negation of every literal in clause is true.
    assigned_true = set()
    for lit in clause:
        if lit in assigned_true:
            # Tautological clause (contains both x and -x) is trivially satisfied.
            return None
        assigned_true.add(-lit)

    for h in hints:
        if h <= 0:
            return f"LRAT_NON_POSITIVE_RUP_HINT:step={step_id},hint={h}"
        hc = active.get(h)
        if hc is None:
            return f"LRAT_USE_AFTER_DELETE_OR_UNKNOWN_CLAUSE:step={step_id},hint={h}"
        unassigned: List[int] = []
        satisfied = False
        for lit in hc:
            if lit in assigned_true:
                satisfied = True
                break
            if -lit not in assigned_true:
                unassigned.append(lit)
        if satisfied:
            return f"LRAT_HINT_ALREADY_SATISFIED:step={step_id},hint={h}"
        if len(unassigned) == 0:
            return None
        if len(unassigned) == 1:
            assigned_true.add(unassigned[0])
        else:
            return f"LRAT_HINT_NOT_UNIT:step={step_id},hint={h},unassigned={len(unassigned)}"
    return f"LRAT_RUP_NO_CONFLICT:step={step_id}"


def _propagate_rup_hints(
    assigned_true: set[int],
    hints: List[int],
    active: Dict[int, Tuple[int, ...]],
    step_id: int,
) -> Tuple[bool, Optional[str]]:
    """Propagate positive RUP hints in-place; return (reached_conflict, error_or_none)."""
    for h in hints:
        hc = active[h]
        unassigned: List[int] = []
        satisfied = False
        for lit in hc:
            if lit in assigned_true:
                satisfied = True
                break
            if -lit not in assigned_true:
                unassigned.append(lit)
        if satisfied:
            return False, f"LRAT_HINT_ALREADY_SATISFIED:step={step_id},hint={h}"
        if len(unassigned) == 0:
            return True, None
        if len(unassigned) == 1:
            assigned_true.add(unassigned[0])
        else:
            return False, f"LRAT_HINT_NOT_UNIT:step={step_id},hint={h},unassigned={len(unassigned)}"
    return False, None


def _check_rat(
    clause: Tuple[int, ...],
    hints: List[int],
    active: Dict[int, Tuple[int, ...]],
    step_id: int,
) -> Optional[str]:
    """Verify a RAT derivation step matching C lrat-check rup_prefix + resolvent semantics."""
    if not clause:
        return f"LRAT_RAT_EMPTY_CLAUSE_FORBIDDEN:step={step_id}"
    pivot = clause[0]
    neg_pivot = -pivot

    # Split hints into leading RUP hints (before first negative hint) and RAT groups.
    rup_prefix: List[int] = []
    groups: Dict[int, List[int]] = {}
    current_neg: Optional[int] = None
    for h in hints:
        if h < 0:
            cid = -h
            if cid in groups:
                return f"LRAT_RAT_DUPLICATE_NEG_HINT:step={step_id},cid={cid}"
            groups[cid] = []
            current_neg = cid
        else:
            if h <= 0:
                return f"LRAT_NON_POSITIVE_RUP_HINT:step={step_id},hint={h}"
            if active.get(h) is None:
                return f"LRAT_USE_AFTER_DELETE_OR_UNKNOWN_CLAUSE:step={step_id},hint={h}"
            if current_neg is None:
                rup_prefix.append(h)
            else:
                groups[current_neg].append(h)

    # Every active clause containing -pivot must be resolved by a negative hint.
    required_cids = [cid for cid, cl in active.items() if neg_pivot in cl]
    for cid in required_cids:
        if cid not in groups:
            return f"LRAT_RAT_MISSING_RESOLVENT:step={step_id},cid={cid}"

    for cid in groups:
        d_clause = active.get(cid)
        if d_clause is None:
            return f"LRAT_USE_AFTER_DELETE_OR_UNKNOWN_CLAUSE:step={step_id},hint=-{cid}"
        if neg_pivot not in d_clause:
            return f"LRAT_RAT_HINT_MISSING_NEG_PIVOT:step={step_id},cid={cid}"

    # Propagate rup_prefix ONCE under ~clause (matching C lrat-check).
    base_assigned: set[int] = set()
    clause_taut = False
    for lit in clause:
        if lit in base_assigned:
            clause_taut = True
            break
        base_assigned.add(-lit)

    prefix_conflict = False
    if not clause_taut:
        prefix_conflict, pref_err = _propagate_rup_hints(base_assigned, rup_prefix, active, step_id)
        if pref_err is not None:
            return f"LRAT_RAT_PREFIX_FAILED:step={step_id}:{pref_err}"

    if clause_taut or prefix_conflict:
        return None

    for cid, sub_hints in groups.items():
        d_clause = active[cid]
        assigned = set(base_assigned)
        resolvent_conflict = False
        for lit in d_clause:
            if lit == neg_pivot:
                continue
            if lit in assigned:
                resolvent_conflict = True
                break
            assigned.add(-lit)
        if resolvent_conflict:
            continue
        sub_conflict, sub_err = _propagate_rup_hints(assigned, sub_hints, active, step_id)
        if sub_err is not None:
            return f"LRAT_RAT_RESOLVENT_FAILED:step={step_id},cid={cid}:{sub_err}"
        if not sub_conflict:
            return f"LRAT_RAT_RESOLVENT_FAILED:step={step_id},cid={cid}:LRAT_RUP_NO_CONFLICT:step={step_id}"

    return None


def verify_lrat_text(
    cnf_text: str,
    lrat_text: str,
    *,
    require_pure_rup: bool = False,
    expected_add_steps: Optional[int] = None,
) -> Dict[str, Any]:
    """Verify an LRAT proof against a DIMACS CNF string (fail-closed)."""
    if expected_add_steps is not None:
        if isinstance(expected_add_steps, bool) or not isinstance(expected_add_steps, int) or expected_add_steps < 1:
            return {
                "verified": False,
                "reason": f"INVALID_EXPECTED_ADD_STEPS_POLICY:{expected_add_steps}",
                "add_steps": 0,
                "delete_steps": 0,
                "rat_steps": 0,
                "extension_vars_used": False,
                "pure_rup_verified": False,
            }
    parsed, cnf_err = parse_dimacs_cnf(cnf_text)
    if cnf_err is not None or parsed is None:
        return {
            "verified": False,
            "reason": cnf_err or "CNF_PARSE_FAILED",
            "add_steps": 0,
            "delete_steps": 0,
            "rat_steps": 0,
            "pure_rup_verified": False,
        }

    num_vars: int = parsed["num_vars"]
    active: Dict[int, Tuple[int, ...]] = dict(parsed["clauses"])
    defined_cids: set[int] = set(parsed["clauses"].keys())
    max_id: int = parsed["num_clauses"]
    add_steps = 0
    delete_steps = 0
    rat_steps = 0
    used_extension_var = False
    derived_empty_clause = False

    lrat_lines, lrat_line_err = _split_strict_lines(lrat_text, "LRAT")
    if lrat_line_err is not None or lrat_lines is None:
        return {
            "verified": False,
            "reason": lrat_line_err or "LRAT_LINE_SPLIT_FAILED",
            "add_steps": 0,
            "delete_steps": 0,
            "rat_steps": 0,
            "pure_rup_verified": False,
        }

    for line_no, raw_line in enumerate(lrat_lines, start=1):
        line = raw_line.strip(" \t")
        if not line or line.startswith("c"):
            continue
        toks_opt, tok_err = _split_ascii_tokens(line, "LRAT", line_no)
        if tok_err is not None or toks_opt is None:
            return {
                "verified": False,
                "reason": tok_err or f"LRAT_INVALID_TOKENS:line={line_no}",
                "add_steps": add_steps,
                "delete_steps": delete_steps,
                "rat_steps": rat_steps,
                "pure_rup_verified": False,
            }
        toks = toks_opt
        if toks[-1] != "0":
            return {
                "verified": False,
                "reason": f"LRAT_MISSING_ZERO_TERMINATOR:line={line_no}",
                "add_steps": add_steps,
                "delete_steps": delete_steps,
                "rat_steps": rat_steps,
                "pure_rup_verified": False,
            }
        if toks[0] == "d":
            del_tokens = toks[1:-1]
            is_del_line = True
            step_id = max_id
        else:
            if len(toks) < 3:
                return {
                    "verified": False,
                    "reason": f"LRAT_TRUNCATED_STEP:line={line_no}",
                    "add_steps": add_steps,
                    "delete_steps": delete_steps,
                    "rat_steps": rat_steps,
                    "pure_rup_verified": False,
                }
            step_id_opt = _parse_ascii_int(toks[0])
            if step_id_opt is None:
                return {
                    "verified": False,
                    "reason": f"LRAT_NON_INT_STEP_ID:line={line_no}",
                    "add_steps": add_steps,
                    "delete_steps": delete_steps,
                    "rat_steps": rat_steps,
                    "pure_rup_verified": False,
                }
            step_id = step_id_opt
            is_del_line = toks[1] == "d"
            del_tokens = toks[2:-1]

        # Deletion step: [id] d <cid1> <cid2> ... 0
        if is_del_line:
            if toks[0] != "d" and (step_id < 1 or step_id > MAX_LRAT_CLAUSE_ID):
                return {
                    "verified": False,
                    "reason": (
                        f"LRAT_INVALID_DELETE_STEP_ID:line={line_no},step={step_id}"
                        if step_id < 1
                        else f"LRAT_STEP_ID_OVERFLOW:line={line_no},step={step_id}"
                    ),
                    "add_steps": add_steps,
                    "delete_steps": delete_steps,
                    "rat_steps": rat_steps,
                    "pure_rup_verified": False,
                }
            for tok in del_tokens:
                del_cid_opt = _parse_ascii_int(tok)
                if del_cid_opt is None:
                    return {
                        "verified": False,
                        "reason": f"LRAT_NON_INT_DELETE_CID:line={line_no}",
                        "add_steps": add_steps,
                        "delete_steps": delete_steps,
                        "rat_steps": rat_steps,
                        "pure_rup_verified": False,
                    }
                del_cid = del_cid_opt
                if del_cid < 1:
                    return {
                        "verified": False,
                        "reason": f"LRAT_INVALID_DELETE_CID:line={line_no},cid={del_cid}",
                        "add_steps": add_steps,
                        "delete_steps": delete_steps,
                        "rat_steps": rat_steps,
                        "extension_vars_used": used_extension_var,
                        "pure_rup_verified": False,
                    }
                if del_cid not in defined_cids:
                    return {
                        "verified": False,
                        "reason": f"LRAT_DELETE_UNDEFINED_CLAUSE_ID:line={line_no},cid={del_cid}",
                        "add_steps": add_steps,
                        "delete_steps": delete_steps,
                        "rat_steps": rat_steps,
                        "extension_vars_used": used_extension_var,
                        "pure_rup_verified": False,
                    }
                active.pop(del_cid, None)
            delete_steps += 1
            continue

        # Addition step: <id> <lit1> ... <litk> 0 <hint1> ... <hintm> 0
        if derived_empty_clause:
            return {
                "verified": False,
                "reason": f"LRAT_TRAILING_STEP_AFTER_EMPTY_CLAUSE:line={line_no},step={step_id}",
                "add_steps": add_steps,
                "delete_steps": delete_steps,
                "rat_steps": rat_steps,
                "extension_vars_used": used_extension_var,
                "pure_rup_verified": False,
            }
        if step_id > MAX_LRAT_CLAUSE_ID:
            return {
                "verified": False,
                "reason": f"LRAT_STEP_ID_OVERFLOW:line={line_no},step={step_id}",
                "add_steps": add_steps,
                "delete_steps": delete_steps,
                "rat_steps": rat_steps,
                "extension_vars_used": used_extension_var,
                "pure_rup_verified": False,
            }
        if step_id <= max_id:
            return {
                "verified": False,
                "reason": f"LRAT_NON_MONOTONE_STEP_ID:line={line_no},step={step_id},max_id={max_id}",
                "add_steps": add_steps,
                "delete_steps": delete_steps,
                "rat_steps": rat_steps,
                "pure_rup_verified": False,
            }

        try:
            zero_idx = toks.index("0", 1)
        except ValueError:
            return {
                "verified": False,
                "reason": f"LRAT_MISSING_CLAUSE_TERMINATOR:line={line_no}",
                "add_steps": add_steps,
                "delete_steps": delete_steps,
                "rat_steps": rat_steps,
                "pure_rup_verified": False,
            }
        if zero_idx == len(toks) - 1:
            return {
                "verified": False,
                "reason": f"LRAT_MISSING_HINT_SECTION:line={line_no}",
                "add_steps": add_steps,
                "delete_steps": delete_steps,
                "rat_steps": rat_steps,
                "pure_rup_verified": False,
            }

        clause_lits: List[int] = []
        for tok in toks[1:zero_idx]:
            lit_opt = _parse_ascii_int(tok)
            if lit_opt is None:
                return {
                    "verified": False,
                    "reason": f"LRAT_NON_INT_LITERAL:line={line_no}",
                    "add_steps": add_steps,
                    "delete_steps": delete_steps,
                    "rat_steps": rat_steps,
                    "pure_rup_verified": False,
                }
            lit = lit_opt
            max_allowed_var = num_vars if require_pure_rup else max(num_vars, MAX_EXTENSION_VAR)
            if not (1 <= abs(lit) <= max_allowed_var):
                return {
                    "verified": False,
                    "reason": f"LRAT_LITERAL_OUT_OF_RANGE:line={line_no},lit={lit},nv={num_vars}",
                    "add_steps": add_steps,
                    "delete_steps": delete_steps,
                    "rat_steps": rat_steps,
                    "extension_vars_used": used_extension_var,
                    "pure_rup_verified": False,
                }
            if abs(lit) > num_vars:
                used_extension_var = True
            clause_lits.append(lit)

        hints: List[int] = []
        for tok in toks[zero_idx + 1 : -1]:
            h_opt = _parse_ascii_int(tok)
            if h_opt is None:
                return {
                    "verified": False,
                    "reason": f"LRAT_NON_INT_HINT:line={line_no}",
                    "add_steps": add_steps,
                    "delete_steps": delete_steps,
                    "rat_steps": rat_steps,
                    "pure_rup_verified": False,
                }
            h = h_opt
            if h == 0:
                return {
                    "verified": False,
                    "reason": f"LRAT_EXTRA_ZERO_IN_HINTS:line={line_no}",
                    "add_steps": add_steps,
                    "delete_steps": delete_steps,
                    "rat_steps": rat_steps,
                    "pure_rup_verified": False,
                }
            if abs(h) > MAX_LRAT_CLAUSE_ID:
                return {
                    "verified": False,
                    "reason": f"LRAT_USE_AFTER_DELETE_OR_UNKNOWN_CLAUSE:step={step_id},hint={h}",
                    "add_steps": add_steps,
                    "delete_steps": delete_steps,
                    "rat_steps": rat_steps,
                    "extension_vars_used": used_extension_var,
                    "pure_rup_verified": False,
                }
            hints.append(h)

        clause_tuple = tuple(clause_lits)
        has_neg_hint = any(h < 0 for h in hints)
        if has_neg_hint:
            if require_pure_rup:
                return {
                    "verified": False,
                    "reason": f"LRAT_RAT_HINT_FORBIDDEN_BY_PURE_RUP_POLICY:line={line_no},step={step_id}",
                    "add_steps": add_steps,
                    "delete_steps": delete_steps,
                    "rat_steps": rat_steps,
                    "pure_rup_verified": False,
                }
            err = _check_rat(clause_tuple, hints, active, step_id)
            rat_steps += 1
        else:
            err = _check_rup(clause_tuple, hints, active, step_id)
            if (
                err is not None
                and err.startswith("LRAT_RUP_NO_CONFLICT:")
                and len(clause_tuple) > 0
                and not require_pure_rup
            ):
                rat_err = _check_rat(clause_tuple, hints, active, step_id)
                if rat_err is None:
                    err = None
                    rat_steps += 1

        if err is not None:
            return {
                "verified": False,
                "reason": err,
                "add_steps": add_steps,
                "delete_steps": delete_steps,
                "rat_steps": rat_steps,
                "pure_rup_verified": False,
            }

        active[step_id] = clause_tuple
        defined_cids.add(step_id)
        max_id = step_id
        add_steps += 1
        if len(clause_tuple) == 0:
            derived_empty_clause = True

    if not derived_empty_clause:
        return {
            "verified": False,
            "reason": "LRAT_NO_EMPTY_CLAUSE_DERIVED",
            "add_steps": add_steps,
            "delete_steps": delete_steps,
            "rat_steps": rat_steps,
            "pure_rup_verified": False,
        }

    if expected_add_steps is not None:
        if isinstance(expected_add_steps, bool) or not isinstance(expected_add_steps, int) or expected_add_steps < 1:
            return {
                "verified": False,
                "reason": f"INVALID_EXPECTED_ADD_STEPS_POLICY:{expected_add_steps}",
                "add_steps": add_steps,
                "delete_steps": delete_steps,
                "rat_steps": rat_steps,
                "pure_rup_verified": False,
            }
        if add_steps != expected_add_steps:
            return {
                "verified": False,
                "reason": f"LRAT_ADD_STEPS_MISMATCH:expected={expected_add_steps},got={add_steps}",
                "add_steps": add_steps,
                "delete_steps": delete_steps,
                "rat_steps": rat_steps,
                "pure_rup_verified": False,
            }

    return {
        "verified": True,
        "reason": "LRAT_VERIFIED",
        "num_vars": num_vars,
        "num_clauses": parsed["num_clauses"],
        "add_steps": add_steps,
        "delete_steps": delete_steps,
        "rat_steps": rat_steps,
        "extension_vars_used": used_extension_var,
        "pure_rup_verified": rat_steps == 0 and not used_extension_var,
    }


def _is_lower_hex64(val: Any) -> bool:
    if not isinstance(val, str) or len(val) != 64:
        return False
    for ch in val:
        if ch not in "0123456789abcdef":
            return False
    return True


def _sanitize_kural3(text: str) -> str:
    return text.replace(chr(36), "[CHR36]")


def load_regular_utf8_file_atomic(
    path: Union[Path, str],
    *,
    label: str = "INPUT",
    max_bytes: int = DEFAULT_MAX_LRAT_FILE_BYTES,
) -> Tuple[str, str]:
    """Single-open fail-closed regular-file reader returning (utf8_text, sha256_hex).

    Enforces O_NOFOLLOW, S_ISREG, max_bytes cap on both fstat and streamed read,
    UTF-8 BOM rejection, strict UTF-8 decoding, and computes SHA-256 over the exact
    in-memory byte buffer that is verified (eliminating hash-vs-verify TOCTOU).
    """
    if isinstance(max_bytes, bool) or not isinstance(max_bytes, int) or max_bytes < 1:
        raise ValueError(f"INVALID_MAX_BYTES:{max_bytes}")
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
    try:
        fd = os.open(str(path), flags)
    except OSError as exc:
        err_msg = exc.strerror or str(exc)
        raise OSError(f"{label}_OPEN_FAILED:{_sanitize_kural3(err_msg)}") from exc
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise ValueError(f"{label}_NOT_REGULAR_FILE")
        if st.st_size > max_bytes:
            raise ValueError(f"{label}_TOO_LARGE:{st.st_size}>{max_bytes}")
        chunks: List[bytes] = []
        total = 0
        while True:
            chunk = os.read(fd, 65536)
            if not chunk:
                break
            total += len(chunk)
            if total > max_bytes:
                raise ValueError(f"{label}_TOO_LARGE:>{max_bytes}")
            chunks.append(chunk)
        raw = b"".join(chunks)
    finally:
        os.close(fd)

    if raw.startswith(bytes([0xEF, 0xBB, 0xBF])):
        raise ValueError(f"{label}_UTF8_BOM_FORBIDDEN")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise ValueError(f"{label}_INVALID_UTF8:{_sanitize_kural3(str(exc))}") from exc
    digest = hashlib.sha256(raw).hexdigest()
    return text, digest


def write_regular_utf8_file_no_symlink(
    path: Union[Path, str],
    content: str,
    *,
    label: str = "OUTPUT",
) -> None:
    """Write UTF-8 text fail-closed, refusing symlink or non-regular targets."""
    target = Path(path)
    try:
        lst = os.lstat(str(target))
        if stat.S_ISLNK(lst.st_mode):
            raise ValueError(f"{label}_SYMLINK_FORBIDDEN")
        if not stat.S_ISREG(lst.st_mode):
            raise ValueError(f"{label}_NOT_REGULAR_FILE")
    except FileNotFoundError:
        parent = target.parent
        if not parent.exists() or not parent.is_dir():
            raise OSError(f"{label}_PARENT_DIR_MISSING")

    flags = (
        os.O_WRONLY
        | os.O_CREAT
        | os.O_TRUNC
        | getattr(os, "O_NOFOLLOW", 0)
    )
    try:
        fd = os.open(str(target), flags, 0o644)
    except OSError as exc:
        err_msg = exc.strerror or str(exc)
        raise OSError(f"{label}_OPEN_FAILED:{_sanitize_kural3(err_msg)}") from exc
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise ValueError(f"{label}_NOT_REGULAR_FILE")
        data = _sanitize_kural3(content).encode("utf-8")
        view = memoryview(data)
        written = 0
        while written < len(data):
            n = os.write(fd, view[written:])
            if n <= 0:
                raise OSError(f"{label}_SHORT_WRITE")
            written += n
    finally:
        os.close(fd)


def _rejected_file_verdict(
    reason: str,
    *,
    require_pure_rup: bool,
    expected_add_steps: Optional[int],
    cnf_sha256: Optional[str] = None,
    proof_sha256: Optional[str] = None,
    cnf_sha256_pin: Optional[str] = None,
    proof_sha256_pin: Optional[str] = None,
    add_steps: int = 0,
    delete_steps: int = 0,
    rat_steps: int = 0,
    extension_vars_used: bool = False,
) -> Dict[str, Any]:
    return {
        "verdict": "REJECTED",
        "verified": False,
        "reason": _sanitize_kural3(reason),
        "verifier": "proofgate.builtin-lrat",
        "cnf_sha256": cnf_sha256,
        "proof_sha256": proof_sha256,
        "num_vars": None,
        "num_clauses": None,
        "add_steps": add_steps,
        "delete_steps": delete_steps,
        "rat_steps": rat_steps,
        "extension_vars_used": extension_vars_used,
        "pure_rup_verified": False,
        "policy": {
            "require_pure_rup": bool(require_pure_rup),
            "expected_add_steps": expected_add_steps,
            "cnf_sha256_pinned": cnf_sha256_pin is not None,
            "proof_sha256_pinned": proof_sha256_pin is not None,
        },
        "qed_accept_allowed": False,
        "trust_boundary": LRAT_TRUST_BOUNDARY_NOTE,
        "exit_code": 2,
    }


def verify_lrat_files(
    cnf_path: Union[Path, str],
    proof_path: Union[Path, str],
    *,
    require_pure_rup: bool = False,
    expected_add_steps: Optional[int] = None,
    cnf_sha256_pin: Optional[str] = None,
    proof_sha256_pin: Optional[str] = None,
    max_bytes: int = DEFAULT_MAX_LRAT_FILE_BYTES,
) -> Dict[str, Any]:
    """Fail-closed file-level DIMACS CNF + LRAT proof verifier."""
    if isinstance(max_bytes, bool) or not isinstance(max_bytes, int) or max_bytes < 1:
        return _rejected_file_verdict(
            f"INVALID_MAX_BYTES:{max_bytes}",
            require_pure_rup=require_pure_rup,
            expected_add_steps=expected_add_steps,
            cnf_sha256_pin=cnf_sha256_pin,
            proof_sha256_pin=proof_sha256_pin,
        )
    if expected_add_steps is not None:
        if isinstance(expected_add_steps, bool) or not isinstance(expected_add_steps, int) or expected_add_steps < 1:
            return _rejected_file_verdict(
                f"INVALID_EXPECTED_ADD_STEPS_POLICY:{expected_add_steps}",
                require_pure_rup=require_pure_rup,
                expected_add_steps=expected_add_steps,
                cnf_sha256_pin=cnf_sha256_pin,
                proof_sha256_pin=proof_sha256_pin,
            )
    if cnf_sha256_pin is not None and not _is_lower_hex64(cnf_sha256_pin):
        return _rejected_file_verdict(
            "INVALID_CNF_SHA256_PIN_FORMAT",
            require_pure_rup=require_pure_rup,
            expected_add_steps=expected_add_steps,
            cnf_sha256_pin=cnf_sha256_pin,
            proof_sha256_pin=proof_sha256_pin,
        )
    if proof_sha256_pin is not None and not _is_lower_hex64(proof_sha256_pin):
        return _rejected_file_verdict(
            "INVALID_PROOF_SHA256_PIN_FORMAT",
            require_pure_rup=require_pure_rup,
            expected_add_steps=expected_add_steps,
            cnf_sha256_pin=cnf_sha256_pin,
            proof_sha256_pin=proof_sha256_pin,
        )

    try:
        cnf_text, cnf_sha = load_regular_utf8_file_atomic(cnf_path, label="CNF", max_bytes=max_bytes)
    except (OSError, ValueError) as exc:
        return _rejected_file_verdict(
            str(exc),
            require_pure_rup=require_pure_rup,
            expected_add_steps=expected_add_steps,
            cnf_sha256_pin=cnf_sha256_pin,
            proof_sha256_pin=proof_sha256_pin,
        )

    if cnf_sha256_pin is not None and cnf_sha != cnf_sha256_pin:
        return _rejected_file_verdict(
            f"CNF_SHA256_PIN_MISMATCH:expected={cnf_sha256_pin},got={cnf_sha}",
            require_pure_rup=require_pure_rup,
            expected_add_steps=expected_add_steps,
            cnf_sha256=cnf_sha,
            cnf_sha256_pin=cnf_sha256_pin,
            proof_sha256_pin=proof_sha256_pin,
        )

    try:
        proof_text, proof_sha = load_regular_utf8_file_atomic(proof_path, label="PROOF", max_bytes=max_bytes)
    except (OSError, ValueError) as exc:
        return _rejected_file_verdict(
            str(exc),
            require_pure_rup=require_pure_rup,
            expected_add_steps=expected_add_steps,
            cnf_sha256=cnf_sha,
            cnf_sha256_pin=cnf_sha256_pin,
            proof_sha256_pin=proof_sha256_pin,
        )

    if proof_sha256_pin is not None and proof_sha != proof_sha256_pin:
        return _rejected_file_verdict(
            f"PROOF_SHA256_PIN_MISMATCH:expected={proof_sha256_pin},got={proof_sha}",
            require_pure_rup=require_pure_rup,
            expected_add_steps=expected_add_steps,
            cnf_sha256=cnf_sha,
            proof_sha256=proof_sha,
            cnf_sha256_pin=cnf_sha256_pin,
            proof_sha256_pin=proof_sha256_pin,
        )

    res = verify_lrat_text(
        cnf_text,
        proof_text,
        require_pure_rup=bool(require_pure_rup),
        expected_add_steps=expected_add_steps,
    )
    if not res.get("verified"):
        return _rejected_file_verdict(
            str(res.get("reason") or "LRAT_REJECTED"),
            require_pure_rup=require_pure_rup,
            expected_add_steps=expected_add_steps,
            cnf_sha256=cnf_sha,
            proof_sha256=proof_sha,
            cnf_sha256_pin=cnf_sha256_pin,
            proof_sha256_pin=proof_sha256_pin,
            add_steps=int(res.get("add_steps", 0)),
            delete_steps=int(res.get("delete_steps", 0)),
            rat_steps=int(res.get("rat_steps", 0)),
            extension_vars_used=bool(res.get("extension_vars_used", False)),
        )

    return {
        "verdict": "VERIFIED",
        "verified": True,
        "reason": "LRAT_VERIFIED",
        "verifier": "proofgate.builtin-lrat",
        "cnf_sha256": cnf_sha,
        "proof_sha256": proof_sha,
        "num_vars": res["num_vars"],
        "num_clauses": res["num_clauses"],
        "add_steps": res["add_steps"],
        "delete_steps": res["delete_steps"],
        "rat_steps": res["rat_steps"],
        "extension_vars_used": bool(res.get("extension_vars_used", False)),
        "pure_rup_verified": bool(res["pure_rup_verified"]),
        "policy": {
            "require_pure_rup": bool(require_pure_rup),
            "expected_add_steps": expected_add_steps,
            "cnf_sha256_pinned": cnf_sha256_pin is not None,
            "proof_sha256_pinned": proof_sha256_pin is not None,
        },
        "qed_accept_allowed": False,
        "trust_boundary": LRAT_TRUST_BOUNDARY_NOTE,
        "exit_code": 0,
    }


def _classify_lrat_failure_target(reason: str) -> str:
    """Classify an LRAT rejection reason as 'cnf', 'backend', or 'proof'."""
    text = str(reason or "").strip()
    if text.startswith(("CNF_", "INVALID_CNF_")):
        return "cnf"
    if text.startswith((
        "CAKE_BINARY_",
        "CAKE_SHA256_PIN_",
        "INVALID_CAKE_",
        "INVALID_BACKEND",
        "INVALID_TIMEOUT",
        "AUTO_BACKEND_CAKE_UNAVAILABLE",
        "BACKEND_BINARY_NOT_FOUND",
        "BACKEND_SPAWN_FAILED",
        "BACKEND_TIMEOUT",
    )):
        return "backend"
    return "proof"


def to_lrat_sarif_210(
    result: Mapping[str, Any],
    *,
    cnf_uri: str,
    proof_uri: str,
) -> Dict[str, Any]:
    """Build OASIS SARIF v2.1.0 report for `check-lrat`."""
    from .sarif_v2_hardened_exporter import normalize_sarif_artifact_uri_v2

    safe_cnf = _sanitize_kural3(cnf_uri)
    safe_proof = _sanitize_kural3(proof_uri)

    selected_backend = result.get("selected_backend")
    requested_backend = result.get("requested_backend")
    verifier = result.get("verifier")
    if selected_backend == "cake_lsr":
        driver_name = "ProofGate cakeml-cake_lsr"
    elif selected_backend == "cake_lpr":
        driver_name = "ProofGate cakeml-cake_lpr"
    elif selected_backend == "python" or (
        selected_backend is None and verifier == "proofgate.builtin-lrat"
    ):
        driver_name = "ProofGate builtin-lrat"
    elif requested_backend in ("cake_lsr", "cake_lpr"):
        driver_name = f"ProofGate cakeml-{requested_backend}"
    else:
        driver_name = "ProofGate dual-track-lrat"

    results: List[Dict[str, Any]] = []
    failure_target: Optional[str] = None
    if not result.get("verified"):
        reason = _sanitize_kural3(str(result.get("reason") or "LRAT_REJECTED"))
        failure_target = _classify_lrat_failure_target(reason)
        if failure_target == "cnf":
            primary_raw = safe_cnf
            related_raw = safe_proof
            related_msg = "Candidate LRAT proof input"
            msg_text = f"DIMACS CNF input validation rejected ({reason})."
        elif failure_target == "backend":
            primary_raw = safe_cnf
            related_raw = safe_proof
            related_msg = "Candidate LRAT proof input"
            msg_text = f"LRAT backend policy/execution rejected ({reason})."
        else:
            primary_raw = safe_proof
            related_raw = safe_cnf
            related_msg = "Bound DIMACS CNF input"
            msg_text = f"LRAT proof verification rejected ({reason})."
        results.append({
            "ruleId": "PG-LRAT-001",
            "level": "error",
            "message": {
                "text": msg_text,
            },
            "locations": [
                {
                    "physicalLocation": {
                        "artifactLocation": {"uri": normalize_sarif_artifact_uri_v2(primary_raw)},
                    }
                }
            ],
            "relatedLocations": [
                {
                    "id": 1,
                    "message": {"text": related_msg},
                    "physicalLocation": {
                        "artifactLocation": {"uri": normalize_sarif_artifact_uri_v2(related_raw)},
                    },
                }
            ],
        })

    artifacts: List[Dict[str, Any]] = []
    for raw_uri, role, raw_sha in (
        (safe_cnf, "cnf", result.get("cnf_sha256")),
        (safe_proof, "proof", result.get("proof_sha256")),
    ):
        artifact_entry: Dict[str, Any] = {
            "location": {"uri": normalize_sarif_artifact_uri_v2(raw_uri)},
            "properties": {"role": role},
        }
        if _is_lower_hex64(raw_sha):
            artifact_entry["hashes"] = {"sha-256": str(raw_sha)}
        artifacts.append(artifact_entry)

    props: Dict[str, Any] = {
        "verdict": str(result.get("verdict", "REJECTED")),
        "reason": _sanitize_kural3(str(result.get("reason", ""))),
        "cnf_sha256": result.get("cnf_sha256"),
        "proof_sha256": result.get("proof_sha256"),
        "pure_rup_verified": bool(result.get("pure_rup_verified", False)),
        "qed_accept_allowed": False,
    }
    if failure_target is not None:
        props["failure_target"] = failure_target
    for opt_key in (
        "requested_backend",
        "selected_backend",
        "proof_format",
        "cnf_content_sha256",
        "proof_content_sha256",
        "backend_sha256",
    ):
        if opt_key in result and result.get(opt_key) is not None:
            val = result.get(opt_key)
            props[opt_key] = _sanitize_kural3(val) if isinstance(val, str) else val
    return {
        "version": "2.1.0",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": driver_name,
                        "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                        "rules": [
                            {
                                "id": "PG-LRAT-001",
                                "name": "LratCertificateVerificationFailure",
                                "shortDescription": {
                                    "text": "DIMACS CNF + LRAT UNSAT certificate failed fail-closed verification.",
                                },
                            }
                        ],
                    }
                },
                "artifacts": artifacts,
                "results": results,
                "properties": props,
            }
        ],
    }


def format_lrat_text_summary(result: Mapping[str, Any]) -> str:
    lines = [
        f"verdict: {result.get('verdict')}",
        f"reason: {_sanitize_kural3(str(result.get('reason')))}",
        f"verifier: {result.get('verifier')}",
    ]
    if result.get("selected_backend") is not None or result.get("proof_format") is not None:
        lines.append(
            f"track: backend={result.get('selected_backend')} format={result.get('proof_format')}"
        )
    lines.extend([
        f"cnf_sha256: {result.get('cnf_sha256')}",
        f"proof_sha256: {result.get('proof_sha256')}",
        f"formula: vars={result.get('num_vars')} clauses={result.get('num_clauses')}",
        (
            f"steps: add={result.get('add_steps')} delete={result.get('delete_steps')} "
            f"rat={result.get('rat_steps')} pure_rup_verified={result.get('pure_rup_verified')}"
        ),
        "qed_accept_allowed: false",
        f"trust_boundary: {LRAT_TRUST_BOUNDARY_NOTE}",
    ])
    return "\n".join(lines)


def run_lrat_self_test() -> Dict[str, Any]:
    """Zero-setup built-in self-test covering Pure-RUP, RAT/BVA, Binary-LRAT, and tamper rejections."""
    import io as _io
    from .lrat_dual_track import (
        ascii_lrat_to_binary,
        ascii_to_blrat_stream,
        decode_binary_lrat_to_ascii,
        pregate_blrat_stream,
    )

    cnf_unsat = (
        "p cnf 2 4\n"
        "1 2 0\n"
        "1 -2 0\n"
        "-1 2 0\n"
        "-1 -2 0\n"
    )
    lrat_rup = (
        "5 1 0 1 2 0\n"
        "6 -1 0 3 4 0\n"
        "6 d 1 2 0\n"
        "7 0 5 6 0\n"
    )
    r_rup = verify_lrat_text(cnf_unsat, lrat_rup, require_pure_rup=True, expected_add_steps=3)

    # Kissat-style BVA fresh variable (var 5 > num_vars=2) + RAT step
    lrat_rat_bva = (
        "5 5 -1 0 0\n"
        "6 1 0 1 2 0\n"
        "7 -1 0 3 4 0\n"
        "8 0 6 7 0\n"
    )
    r_rat_ok = verify_lrat_text(cnf_unsat, lrat_rat_bva, require_pure_rup=False, expected_add_steps=4)
    r_rat_blocked = verify_lrat_text(cnf_unsat, lrat_rat_bva, require_pure_rup=True)

    # Tautology on extension variable (10 > num_vars=2): pure_rup_verified must be False
    lrat_ext_taut = (
        "5 10 -10 0 0\n"
        "6 1 0 1 2 0\n"
        "7 -1 0 3 4 0\n"
        "8 0 6 7 0\n"
    )
    r_ext_taut = verify_lrat_text(cnf_unsat, lrat_ext_taut, require_pure_rup=False)
    r_ext_taut_strict = verify_lrat_text(cnf_unsat, lrat_ext_taut, require_pure_rup=True)

    # Use-after-delete tamper
    lrat_uad = (
        "5 1 0 1 2 0\n"
        "5 d 5 0\n"
        "6 -1 0 3 4 0\n"
        "7 0 5 6 0\n"
    )
    r_uad = verify_lrat_text(cnf_unsat, lrat_uad)

    # Truncated proof without empty clause
    r_no_empty = verify_lrat_text(cnf_unsat, "5 1 0 1 2 0\n6 -1 0 3 4 0\n")

    # Bare-CR comment smuggling
    r_bare_cr = verify_lrat_text(cnf_unsat, "c comment\r5 1 0 1 2 0\n")
    # Undefined / out-of-bounds clause deletion rejected while idempotent defined delete passes
    r_undef_del = verify_lrat_text(cnf_unsat, "5 1 0 1 2 0\n5 d 999999 0\n6 -1 0 3 4 0\n7 0 5 6 0\n")
    r_gap_del = verify_lrat_text(cnf_unsat, "100 1 0 1 2 0\n100 d 50 0\n101 -1 0 3 4 0\n102 0 100 101 0\n")
    r_idem_del = verify_lrat_text(cnf_unsat, "5 1 0 1 2 0\n5 d 1 1 0\n6 -1 0 3 4 0\n7 0 5 6 0\n")

    # Binary-LRAT LEB128 roundtrip + M03 truncated final 0x00 rejection + strict-deletion bitset
    blrat_rup = ascii_lrat_to_binary(lrat_rup)
    dec_txt, dec_err = decode_binary_lrat_to_ascii(blrat_rup, initial_last_id=4, require_pure_rup=True)
    _, m03_err = decode_binary_lrat_to_ascii(blrat_rup[:-1], initial_last_id=4, require_pure_rup=False)
    pre_ok = pregate_blrat_stream(_io.BytesIO(blrat_rup), None, 2, 4, require_pure_rup=True, strict_deletions=True)
    pre_m03 = pregate_blrat_stream(_io.BytesIO(blrat_rup[:-1]), None, 2, 4)
    pre_dbl_del = ascii_to_blrat_stream(
        _io.BytesIO(b"5 1 0 1 2 0\n5 d 1 1 0\n6 -1 0 3 4 0\n7 0 5 6 0\n"),
        None,
        2,
        4,
        strict_deletions=True,
    )

    checks = {
        "pure_rup_verified": bool(r_rup["verified"] and r_rup["pure_rup_verified"] and r_rup["add_steps"] == 3),
        "rat_bva_accepted_by_default_and_blocked_by_pure_rup": bool(
            r_rat_ok["verified"]
            and not r_rat_ok["pure_rup_verified"]
            and r_rat_ok["extension_vars_used"]
            and not r_rat_blocked["verified"]
        ),
        "extension_var_tautology_pure_rup_parity": bool(
            r_ext_taut["verified"]
            and not r_ext_taut["pure_rup_verified"]
            and not r_ext_taut_strict["verified"]
        ),
        "use_after_delete_rejected": bool(
            not r_uad["verified"] and "LRAT_USE_AFTER_DELETE_OR_UNKNOWN_CLAUSE" in str(r_uad["reason"])
        ),
        "missing_empty_clause_rejected": bool(
            not r_no_empty["verified"] and r_no_empty["reason"] == "LRAT_NO_EMPTY_CLAUSE_DERIVED"
        ),
        "bare_cr_comment_smuggling_rejected": bool(
            not r_bare_cr["verified"] and r_bare_cr["reason"] == "LRAT_BARE_CR_FORBIDDEN"
        ),
        "undefined_and_gap_delete_cid_rejected": bool(
            not r_undef_del["verified"]
            and "LRAT_DELETE_UNDEFINED_CLAUSE_ID" in str(r_undef_del["reason"])
            and not r_gap_del["verified"]
            and "LRAT_DELETE_UNDEFINED_CLAUSE_ID" in str(r_gap_del["reason"])
            and r_idem_del["verified"]
        ),
        "binary_lrat_roundtrip_and_m03_eof_rejected": bool(
            dec_err is None
            and dec_txt is not None
            and m03_err is not None
            and pre_ok.get("ok") is True
            and pre_m03.get("ok") is False
        ),
        "streaming_strict_deletions_double_delete_rejected": bool(
            pre_dbl_del.get("ok") is False
            and "DANGLING_OR_DOUBLE_DELETION" in str(pre_dbl_del.get("reason"))
        ),
    }
    all_pass = all(checks.values())
    return {
        "verdict": "ACCEPT" if all_pass else "REJECT",
        "all_pass": all_pass,
        "verifier": "proofgate.builtin-lrat",
        "checks": checks,
        "qed_accept_allowed": False,
        "trust_boundary": LRAT_TRUST_BOUNDARY_NOTE,
    }


def register_check_lrat_arguments(parser: argparse.ArgumentParser) -> None:
    parser.add_argument(
        "cnf_pos",
        nargs="?",
        type=Path,
        default=None,
        metavar="CNF",
        help="Optional positional DIMACS CNF(.gz/.xz) path (alternative to --cnf)",
    )
    parser.add_argument(
        "proof_pos",
        nargs="?",
        type=Path,
        default=None,
        metavar="PROOF",
        help="Optional positional LRAT/BLRAT(.gz/.xz) path (alternative to --proof)",
    )
    parser.add_argument(
        "--self-test",
        action="store_true",
        help="Run built-in zero-setup Pure-RUP, RAT/BVA, Binary-LRAT, and tamper-rejection self-test",
    )
    parser.add_argument(
        "--cnf",
        type=Path,
        default=None,
        help="Path to DIMACS CNF(.gz/.xz) file (O_NOFOLLOW, regular file, strict DIMACS hygiene)",
    )
    parser.add_argument(
        "--proof",
        type=Path,
        default=None,
        help="Path to ASCII LRAT or Binary-LRAT (.lrat/.blrat, optional .gz/.xz) file (O_NOFOLLOW, regular file)",
    )
    parser.add_argument(
        "--backend",
        choices=("auto", "python", "cake_lpr", "cake_lsr"),
        default="auto",
        help="Verification backend: auto (default), python (zero-binary stdlib), cake_lpr, or cake_lsr (O(1)-RAM stream)",
    )
    parser.add_argument(
        "--proof-format",
        choices=("auto", "ascii", "binary", "blrat"),
        default="auto",
        help="LRAT proof wire format: auto (default, with format-confusion defense), ascii, or binary/blrat",
    )
    parser.add_argument(
        "--require-pure-rup",
        action="store_true",
        help="Trusted policy: reject any negative/RAT hint or BVA extension variable outside 1..num_vars",
    )
    parser.add_argument(
        "--forbid-extension-vars",
        action="store_true",
        help="Trusted policy: reject any literal outside 1..num_vars while allowing non-extension RAT steps",
    )
    parser.add_argument(
        "--strict-deletions",
        action="store_true",
        help="Trusted policy: reject double deletion of already-deleted clause IDs in addition to undefined IDs",
    )
    parser.add_argument(
        "--expected-add-steps",
        type=int,
        default=None,
        help="Trusted policy: require exact LRAT addition-step count (>= 1)",
    )
    parser.add_argument(
        "--cnf-sha256",
        type=str,
        default=None,
        help="Optional 64-lowercase-hex SHA-256 pin that on-disk CNF must match before verification",
    )
    parser.add_argument(
        "--proof-sha256",
        type=str,
        default=None,
        help="Optional 64-lowercase-hex SHA-256 pin that on-disk proof must match before verification",
    )
    parser.add_argument(
        "--cake-sha256",
        type=str,
        default=None,
        help="Optional 64-lowercase-hex SHA-256 pin that the CakeML backend binary must match before spawn",
    )
    parser.add_argument(
        "--max-bytes",
        type=int,
        default=None,
        help="Optional hard maximum on-disk byte size for CNF and proof (default: 64 MiB Python, 16 GiB CakeML stream)",
    )
    parser.add_argument(
        "--python-max-bytes",
        type=int,
        default=524288,
        help="Decompressed proof byte threshold above which --backend auto prefers streaming CakeML (default: 524288)",
    )
    parser.add_argument(
        "--cml-heap-mib",
        type=int,
        default=4096,
        help="CakeML runtime heap size in MiB via CML_HEAP_SIZE (default: 4096)",
    )
    parser.add_argument(
        "--timeout-sec",
        type=float,
        default=300.0,
        help="Timeout in seconds for external CakeML backend execution (default: 300.0)",
    )
    parser.add_argument(
        "--convert-blrat-out",
        type=Path,
        default=None,
        help="O(1)-RAM streaming converter: transcode ASCII LRAT(.gz/.xz) to canonical Binary-LRAT(.gz/.xz) at this path",
    )
    parser.add_argument(
        "--format",
        choices=("json", "text", "sarif"),
        default="json",
        help="Output format on stdout: json (default), text, or sarif (OASIS SARIF v2.1.0)",
    )
    parser.add_argument(
        "--sarif-out",
        type=Path,
        default=None,
        help="Optional file path to write OASIS SARIF v2.1.0 output",
    )


def _emit_cli_arg_error(message: str, *, fmt: str = "json") -> int:
    payload_res: Dict[str, Any] = {
        "verdict": "REJECTED",
        "verified": False,
        "reason": _sanitize_kural3(message),
        "error": _sanitize_kural3(message),
        "qed_accept_allowed": False,
        "trust_boundary": LRAT_TRUST_BOUNDARY_NOTE,
    }
    if fmt == "sarif":
        print(
            json.dumps(
                to_lrat_sarif_210(payload_res, cnf_uri="cli/cnf", proof_uri="cli/proof"),
                indent=2,
                ensure_ascii=True,
            )
        )
    elif fmt == "text":
        print("verdict: REJECTED" + chr(10) + "reason: " + _sanitize_kural3(message))
    else:
        print(json.dumps(payload_res, indent=2, ensure_ascii=True))
    return 2


def dispatch_check_lrat_args(args: argparse.Namespace) -> int:
    from .lrat_dual_track import convert_ascii_to_blrat_file, verify_lrat_stream_files

    cnf_pos = getattr(args, "cnf_pos", None)
    proof_pos = getattr(args, "proof_pos", None)
    has_pos = cnf_pos is not None or proof_pos is not None
    has_flag_files = args.cnf is not None or args.proof is not None

    if has_pos and has_flag_files:
        return _emit_cli_arg_error("Specify CNF and proof either positionally or via --cnf/--proof, not both", fmt=str(getattr(args, "format", "json") or "json"))

    cnf_path = cnf_pos if has_pos else args.cnf
    proof_path = proof_pos if has_pos else args.proof
    has_files = cnf_path is not None or proof_path is not None

    if bool(args.self_test) and has_files:
        return _emit_cli_arg_error("--self-test cannot be combined with --cnf or --proof", fmt=str(getattr(args, "format", "json") or "json"))

    backend = str(getattr(args, "backend", "auto") or "auto")
    proof_format = str(getattr(args, "proof_format", "auto") or "auto")
    forbid_ext = bool(getattr(args, "forbid_extension_vars", False))
    strict_del = bool(getattr(args, "strict_deletions", False))
    cake_sha256 = getattr(args, "cake_sha256", None)
    convert_out = getattr(args, "convert_blrat_out", None)
    python_max_bytes = int(getattr(args, "python_max_bytes", 524288))
    cml_heap_mib = int(getattr(args, "cml_heap_mib", 4096))
    timeout_sec = float(getattr(args, "timeout_sec", 300.0))
    if not math.isfinite(timeout_sec) or timeout_sec <= 0.0:
        return _emit_cli_arg_error(
            "INVALID_TIMEOUT_SECONDS: --timeout-sec must be finite and > 0",
            fmt=str(getattr(args, "format", "json") or "json"),
        )

    if bool(args.self_test):
        if (
            any(
                x is not None
                for x in (
                    args.expected_add_steps,
                    args.cnf_sha256,
                    args.proof_sha256,
                    cake_sha256,
                    convert_out,
                    args.sarif_out,
                )
            )
            or bool(args.require_pure_rup)
            or forbid_ext
            or strict_del
            or backend != "auto"
            or proof_format != "auto"
        ):
            return _emit_cli_arg_error("--self-test cannot be combined with policy pins, backend flags, or --sarif-out", fmt=str(getattr(args, "format", "json") or "json"))
        st = run_lrat_self_test()
        if args.format == "text":
            print(f"verdict: {st['verdict']}\nall_pass: {st['all_pass']}")
        else:
            print(json.dumps(st, indent=2, ensure_ascii=True))
        return 0 if st["all_pass"] else 2

    if cnf_path is None or proof_path is None:
        return _emit_cli_arg_error("Specify either --self-test or both CNF and proof paths (--cnf/--proof or positional)", fmt=str(getattr(args, "format", "json") or "json"))

    if convert_out is not None:
        if backend != "auto" or cake_sha256 is not None or args.sarif_out is not None or args.format == "sarif":
            return _emit_cli_arg_error("--convert-blrat-out cannot be combined with --backend, --cake-sha256, or SARIF")
        conv_res = convert_ascii_to_blrat_file(
            cnf_path,
            proof_path,
            convert_out,
            require_pure_rup=bool(args.require_pure_rup),
            forbid_extension_vars=forbid_ext,
            strict_deletions=strict_del,
            max_disk_bytes=args.max_bytes,
            expected_add_steps=args.expected_add_steps,
            cnf_sha256_pin=args.cnf_sha256,
            proof_sha256_pin=args.proof_sha256,
        )
        if args.format == "text":
            print(f"verdict: {conv_res.get('verdict')}\nreason: {conv_res.get('reason')}")
        else:
            print(json.dumps(conv_res, indent=2, ensure_ascii=True))
        return int(conv_res.get("exit_code", 0 if conv_res.get("ok") else 2))

    result = verify_lrat_stream_files(
        cnf_path,
        proof_path,
        backend=backend,
        proof_format=proof_format,
        require_pure_rup=bool(args.require_pure_rup),
        forbid_extension_vars=forbid_ext,
        strict_deletions=strict_del,
        expected_add_steps=args.expected_add_steps,
        cnf_sha256_pin=args.cnf_sha256,
        proof_sha256_pin=args.proof_sha256,
        cake_sha256_pin=cake_sha256,
        max_disk_bytes=args.max_bytes,
        python_max_bytes=python_max_bytes,
        cml_heap_mib=cml_heap_mib,
        timeout_s=timeout_sec,
    )

    sarif_doc: Optional[Dict[str, Any]] = None
    if args.format == "sarif" or args.sarif_out is not None:
        sarif_doc = to_lrat_sarif_210(
            result,
            cnf_uri=str(cnf_path),
            proof_uri=str(proof_path),
        )

    if args.sarif_out is not None and sarif_doc is not None:
        try:
            write_regular_utf8_file_no_symlink(
                args.sarif_out,
                json.dumps(sarif_doc, indent=2, ensure_ascii=True) + "\n",
                label="SARIF_OUT",
            )
        except (OSError, ValueError) as exc:
            err_res = dict(result)
            err_res["verdict"] = "REJECTED"
            err_res["verified"] = False
            err_res["reason"] = _sanitize_kural3(str(exc))
            err_res["exit_code"] = 2
            print(json.dumps(err_res, indent=2, ensure_ascii=True))
            return 2

    if args.format == "sarif" and sarif_doc is not None:
        print(json.dumps(sarif_doc, indent=2, ensure_ascii=True))
    elif args.format == "text":
        print(format_lrat_text_summary(result))
    else:
        print(json.dumps(result, indent=2, ensure_ascii=True))
    return int(result["exit_code"])


def build_lrat_cli_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="python3 -m proofgate.lrat_checker",
        description=(
            "Dual-track stdlib + CakeML streaming LRAT/BLRAT(.gz/.xz) UNSAT certificate verifier "
            "with fail-closed file, format-confusion, and policy guards."
        ),
    )
    register_check_lrat_arguments(parser)
    return parser


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = build_lrat_cli_parser()
    args = parser.parse_args(argv)
    return dispatch_check_lrat_args(args)


if __name__ == "__main__":
    raise SystemExit(main())
