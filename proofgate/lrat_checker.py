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

from typing import Any, Dict, List, Optional, Tuple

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
    """Parse pure-ASCII integer token ([+-]?[0-9]+), rejecting Unicode digits."""
    if not tok:
        return None
    start = 1 if tok[0] in ("+", "-") else 0
    if start == len(tok):
        return None
    for ch in tok[start:]:
        if not ("0" <= ch <= "9"):
            return None
    return int(tok)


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
    max_id: int = parsed["num_clauses"]
    add_steps = 0
    delete_steps = 0
    rat_steps = 0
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

        # Deletion step: <id> d <cid1> <cid2> ... 0
        if toks[1] == "d":
            if step_id < 1:
                return {
                    "verified": False,
                    "reason": f"LRAT_INVALID_DELETE_STEP_ID:line={line_no},step={step_id}",
                    "add_steps": add_steps,
                    "delete_steps": delete_steps,
                    "rat_steps": rat_steps,
                    "pure_rup_verified": False,
                }
            for tok in toks[2:-1]:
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
                        "pure_rup_verified": False,
                    }
                active.pop(del_cid, None)
            delete_steps += 1
            continue

        # Addition step: <id> <lit1> ... <litk> 0 <hint1> ... <hintm> 0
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
            max_allowed_var = num_vars if require_pure_rup else max(num_vars, 10_000_000)
            if not (1 <= abs(lit) <= max_allowed_var):
                return {
                    "verified": False,
                    "reason": f"LRAT_LITERAL_OUT_OF_RANGE:line={line_no},lit={lit},nv={num_vars}",
                    "add_steps": add_steps,
                    "delete_steps": delete_steps,
                    "rat_steps": rat_steps,
                    "pure_rup_verified": False,
                }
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
        "pure_rup_verified": rat_steps == 0,
    }
