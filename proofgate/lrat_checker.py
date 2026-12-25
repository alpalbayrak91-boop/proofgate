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


def parse_dimacs_cnf(cnf_text: str) -> Tuple[Optional[Dict[str, Any]], Optional[str]]:
    """Parse a DIMACS CNF string strictly (fail-closed)."""
    num_vars: Optional[int] = None
    num_clauses: Optional[int] = None
    clauses: Dict[int, Tuple[int, ...]] = {}
    current: List[int] = []
    cid = 0

    for raw_line in cnf_text.splitlines():
        line = raw_line.strip()
        if not line or line.startswith("c"):
            continue
        if line.startswith("p "):
            if num_vars is not None:
                return None, "CNF_DUPLICATE_HEADER"
            parts = line.split()
            if len(parts) != 4 or parts[1] != "cnf":
                return None, "CNF_MALFORMED_HEADER"
            try:
                num_vars = int(parts[2])
                num_clauses = int(parts[3])
            except ValueError:
                return None, "CNF_NON_INT_HEADER"
            if num_vars < 0 or num_clauses < 0:
                return None, "CNF_NEGATIVE_HEADER"
            continue
        if num_vars is None:
            return None, "CNF_CLAUSE_BEFORE_HEADER"
        for tok in line.split():
            try:
                lit = int(tok)
            except ValueError:
                return None, f"CNF_NON_INT_TOKEN:{tok}"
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


def _check_rat(
    clause: Tuple[int, ...],
    hints: List[int],
    active: Dict[int, Tuple[int, ...]],
    step_id: int,
) -> Optional[str]:
    """Verify a RAT derivation step with negative clause-ID pivot hints."""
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
            if current_neg is None:
                rup_prefix.append(h)
            else:
                groups[current_neg].append(h)

    # Every active clause containing -pivot must be resolved by a negative hint.
    required_cids = [cid for cid, cl in active.items() if neg_pivot in cl]
    for cid in required_cids:
        if cid not in groups:
            return f"LRAT_RAT_MISSING_RESOLVENT:step={step_id},cid={cid}"

    for cid, sub_hints in groups.items():
        d_clause = active.get(cid)
        if d_clause is None:
            return f"LRAT_USE_AFTER_DELETE_OR_UNKNOWN_CLAUSE:step={step_id},hint=-{cid}"
        if neg_pivot not in d_clause:
            return f"LRAT_RAT_HINT_MISSING_NEG_PIVOT:step={step_id},cid={cid}"
        resolvent = tuple(list(clause) + [lit for lit in d_clause if lit != neg_pivot])
        # Tautological resolvent is trivially satisfied; otherwise verify RUP with rup_prefix + sub_hints.
        lit_set = set(resolvent)
        if any(-lit in lit_set for lit in lit_set):
            continue
        err = _check_rup(resolvent, rup_prefix + sub_hints, active, step_id)
        if err is not None:
            return f"LRAT_RAT_RESOLVENT_FAILED:step={step_id},cid={cid}:{err}"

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

    for line_no, raw_line in enumerate(lrat_text.splitlines(), start=1):
        line = raw_line.strip()
        if not line or line.startswith("c"):
            continue
        toks = line.split()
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
        try:
            step_id = int(toks[0])
        except ValueError:
            return {
                "verified": False,
                "reason": f"LRAT_NON_INT_STEP_ID:line={line_no}",
                "add_steps": add_steps,
                "delete_steps": delete_steps,
                "rat_steps": rat_steps,
                "pure_rup_verified": False,
            }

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
                try:
                    del_cid = int(tok)
                except ValueError:
                    return {
                        "verified": False,
                        "reason": f"LRAT_NON_INT_DELETE_CID:line={line_no}",
                        "add_steps": add_steps,
                        "delete_steps": delete_steps,
                        "rat_steps": rat_steps,
                        "pure_rup_verified": False,
                    }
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
            try:
                lit = int(tok)
            except ValueError:
                return {
                    "verified": False,
                    "reason": f"LRAT_NON_INT_LITERAL:line={line_no}",
                    "add_steps": add_steps,
                    "delete_steps": delete_steps,
                    "rat_steps": rat_steps,
                    "pure_rup_verified": False,
                }
            if not (1 <= abs(lit) <= num_vars):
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
            try:
                h = int(tok)
            except ValueError:
                return {
                    "verified": False,
                    "reason": f"LRAT_NON_INT_HINT:line={line_no}",
                    "add_steps": add_steps,
                    "delete_steps": delete_steps,
                    "rat_steps": rat_steps,
                    "pure_rup_verified": False,
                }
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
            break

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
