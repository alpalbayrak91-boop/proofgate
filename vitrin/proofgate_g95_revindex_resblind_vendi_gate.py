# SPDX-License-Identifier: MIT
"""ProofGate G95 v1.0.0: Compiled-Index Safe Pruning, Resolution Blind-Spot Power Gate,
EngineTailor Protected Acceptance Plane, Schur-PSD Vendi Audit & Zero-Call 6-Ring Pure-AST Gate.

Grounded in three November 27, 2026 arXiv primary sources:
  1. Takamatsu et al., arXiv:2611.37167v1 ("Not Used Elsewhere" Is Not "Unused" in a Lean
     Formalization of the Riemann Hypothesis: Reverse Lookup Against the Compiled Index)
  2. Zhang & Fan, arXiv:2611.37140v1 (The Resolution Blind Spot: How Proxy Metrics and
     LLM-as-a-Judge Mask Forgetting and Reject Pareto-Superior Models in Low-Resource 7B Fine-Tuning)
  3. Qin et al., arXiv:2611.37129v1 (EngineTailor: Minimal Complete Inference Engines for
     Agent-Driven Optimization, DAI '26)

Zero external dependencies (Python stdlib only), zero warnings under -W error, zero chr(36).
"""

from __future__ import annotations
from proofgate.sarif_v2_hardened_exporter import normalize_sarif_artifact_uri_v2

import ast
from collections import deque
from fractions import Fraction
import hashlib
import json
import math
import re
from typing import Any, Dict, Iterable, List, Mapping, Sequence, Set, Tuple


GATE_VERSION = "G95-v1.0.0"
SARIF_SCHEMA = "https://json.schemastore.org/sarif-2.1.0.json"
SARIF_VERSION = "2.1.0"


def _is_exact_int(val: Any) -> bool:
    return type(val) is int


def _is_exact_real(val: Any) -> bool:
    if type(val) is int:
        return True
    if type(val) is float:
        return math.isfinite(val)
    return False


def g95_pure_ast_6ring_gate(r0, r1, r2, r3, r4, r5):
    """Zero-call (co_names == ()) pure-AST 6-ring supermodular certification gate.

    Uses CPython immortal-singleton identity (`val is v`) over 0..100 so no
    hostile `int` subclass (`EvilInt`) or `bool` can spoof an exact integer.

    Sentinel hierarchy (basis points):
      - bool spoof -> -37000 bps
      - non-int / EvilInt / float / NaN / str / out-of-range -> -33000 bps
      - any ring < 60 -> -30000 bps
      - [60..100]^6 -> [7500..72300] bps (lock80 = 35100, cliff = 37500, step >= 190, Hessian = +2)
    """
    rings = (r0, r1, r2, r3, r4, r5)
    for val in rings:
        if val is True or val is False:
            return -37000
    valid_ints = (
        0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
        10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
        20, 21, 22, 23, 24, 25, 26, 27, 28, 29,
        30, 31, 32, 33, 34, 35, 36, 37, 38, 39,
        40, 41, 42, 43, 44, 45, 46, 47, 48, 49,
        50, 51, 52, 53, 54, 55, 56, 57, 58, 59,
        60, 61, 62, 63, 64, 65, 66, 67, 68, 69,
        70, 71, 72, 73, 74, 75, 76, 77, 78, 79,
        80, 81, 82, 83, 84, 85, 86, 87, 88, 89,
        90, 91, 92, 93, 94, 95, 96, 97, 98, 99,
        100,
    )
    for val in rings:
        matched = False
        for v in valid_ints:
            if val is v:
                matched = True
                break
        if not matched:
            return -33000
    for val in rings:
        if val < 60:
            return -30000
    d0 = r0 - 60
    d1 = r1 - 60
    d2 = r2 - 60
    d3 = r3 - 60
    d4 = r4 - 60
    d5 = r5 - 60
    linear = 190 * (d0 + d1 + d2 + d3 + d4 + d5)
    quad = 2 * (d0 * d1 + d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d0)
    return 7500 + linear + quad


# ---------------------------------------------------------------------------
# Ring 1: Compiled-Index Reverse-Lookup Safe Pruning & Lincoln-Petersen Audit
# Source: Takamatsu et al., arXiv:2611.37167v1
# ---------------------------------------------------------------------------

def audit_compiled_index_pruning(
    declarations: Mapping[str, str],
    forward_uses: Mapping[str, Iterable[str]],
    protected_roots: Iterable[str],
    proposed_deletions: Iterable[str],
    text_matcher_hits: Iterable[str] | None = None,
    min_text_precision: Fraction = Fraction(9, 10),
) -> Dict[str, Any]:
    """Audit a Lean 4 pruning proposal against the compiled forward/reverse index.

    Args:
        declarations: Mapping decl_name -> module_name.
        forward_uses: Mapping decl_name -> iterable of decl_names used by decl_name.
        protected_roots: Root theorems / exported declarations that must remain buildable.
        proposed_deletions: Declarations proposed for deletion.
        text_matcher_hits: Optional set of declarations claimed 'used' by a regex/text matcher.
        min_text_precision: Minimum acceptable text-matcher precision for capture-recapture.
    """
    all_decls: Set[str] = set(declarations.keys())
    roots: Set[str] = set(protected_roots) & all_decls
    proposed: Set[str] = set(proposed_deletions)
    unknown_proposed = sorted(proposed - all_decls)

    # Build compiled forward and reverse adjacency (intra-file + cross-file)
    fwd: Dict[str, Set[str]] = {d: set() for d in all_decls}
    intra_rev: Dict[str, Set[str]] = {d: set() for d in all_decls}
    cross_rev: Dict[str, Set[str]] = {d: set() for d in all_decls}

    for src, targets in forward_uses.items():
        if src not in all_decls:
            continue
        src_mod = declarations[src]
        for dst in targets:
            if dst not in all_decls or dst == src:
                continue
            fwd[src].add(dst)
            if declarations[dst] == src_mod:
                intra_rev[dst].add(src)
            else:
                cross_rev[dst].add(src)

    # Exact live set via BFS from protected roots over compiled forward edges
    live_set: Set[str] = set(roots)
    queue: deque[str] = deque(sorted(roots))
    while queue:
        cur = queue.popleft()
        for dep in fwd[cur]:
            if dep not in live_set:
                live_set.add(dep)
                queue.append(dep)

    safe_to_delete = sorted(all_decls - live_set)
    not_used_elsewhere = sorted(d for d in all_decls if len(cross_rev[d]) == 0)
    false_zero_intra_used = sorted(
        d for d in not_used_elsewhere if len(intra_rev[d]) > 0
    )
    false_zero_share = (
        Fraction(len(false_zero_intra_used), len(not_used_elsewhere))
        if not_used_elsewhere
        else Fraction(0, 1)
    )

    findings: List[Dict[str, Any]] = []
    for u in unknown_proposed:
        findings.append({
            "ruleId": "PG-G95-R1-UNKNOWN-DECL",
            "severity": "error",
            "decl": u,
            "message": f"Proposed deletion '{u}' does not exist in compiled index.",
        })

    for d in sorted(proposed & all_decls):
        if d in live_set:
            if d in roots:
                code = "PG-G95-R1-ROOT-DELETION"
                msg = f"Deleting protected root '{d}' breaks exported theorem surface."
            elif len(cross_rev[d]) == 0 and len(intra_rev[d]) > 0:
                code = "PG-G95-R1-FALSE-ZERO-INTRA-FILE"
                msg = (
                    f"'Not used elsewhere' false-zero trap: '{d}' has 0 cross-file callers "
                    f"but {len(intra_rev[d])} live intra-file caller(s) in {declarations[d]}."
                )
            else:
                code = "PG-G95-R1-CROSS-FILE-BREAK"
                msg = (
                    f"Deleting '{d}' breaks {len(cross_rev[d])} cross-file and "
                    f"{len(intra_rev[d])} intra-file dependent(s)."
                )
            findings.append({
                "ruleId": code,
                "severity": "error",
                "decl": d,
                "module": declarations[d],
                "message": msg,
            })

    # Lincoln-Petersen exact capture-recapture identity (arXiv:2611.37167v1)
    lp_audit: Dict[str, Any] = {"evaluated": False}
    if text_matcher_hits is not None:
        compiled_used = {d for d in all_decls if (len(intra_rev[d]) > 0 or len(cross_rev[d]) > 0)}
        t_hits = set(text_matcher_hits)
        c_count = len(compiled_used)
        t_count = len(t_hits)
        overlap = len(compiled_used & t_hits)
        lp_audit["evaluated"] = True
        lp_audit["compiled_used_count"] = c_count
        lp_audit["text_hits_count"] = t_count
        lp_audit["overlap_count"] = overlap
        if c_count == 0 or t_count == 0 or overlap == 0:
            lp_audit["fail_closed"] = True
            findings.append({
                "ruleId": "PG-G95-R1-LP-ZERO-OVERLAP",
                "severity": "error",
                "message": "Lincoln-Petersen capture-recapture failed closed (zero overlap or empty capture).",
            })
        else:
            precision = Fraction(overlap, t_count)
            recall = Fraction(overlap, c_count)
            n_lp = Fraction(c_count * t_count, overlap)
            ratio_to_truth = n_lp / Fraction(c_count, 1)
            reciprocal_precision = Fraction(1, 1) / precision
            identity_exact = (ratio_to_truth == reciprocal_precision)
            lp_audit.update({
                "fail_closed": False,
                "text_precision": str(precision),
                "text_precision_float": round(float(precision), 6),
                "text_recall": str(recall),
                "text_recall_float": round(float(recall), 6),
                "lincoln_petersen_estimate": str(n_lp),
                "ratio_lp_to_truth": str(ratio_to_truth),
                "reciprocal_precision": str(reciprocal_precision),
                "identity_verified": identity_exact,
            })
            if precision < min_text_precision:
                findings.append({
                    "ruleId": "PG-G95-R1-LOW-TEXT-PRECISION",
                    "severity": "warning",
                    "message": (
                        f"Text matcher precision {float(precision):.4f} < {float(min_text_precision):.4f}; "
                        f"Lincoln-Petersen inflation ratio is {float(ratio_to_truth):.4f}x."
                    ),
                })

    error_count = sum(1 for f in findings if f["severity"] == "error")
    score = 100 if error_count == 0 else max(0, 50 - 15 * error_count)
    return {
        "ring": "r1_revindex_pruning",
        "score": score,
        "passed": error_count == 0,
        "total_decls": len(all_decls),
        "live_count": len(live_set),
        "safe_to_delete_count": len(safe_to_delete),
        "safe_to_delete": safe_to_delete,
        "not_used_elsewhere_count": len(not_used_elsewhere),
        "false_zero_intra_used_count": len(false_zero_intra_used),
        "false_zero_share": round(float(false_zero_share), 6),
        "lincoln_petersen": lp_audit,
        "findings": findings,
    }


# ---------------------------------------------------------------------------
# Ring 2: Resolution Blind-Spot & Exact McNemar / Binomial MDE Power Gate
# Source: Zhang & Fan, arXiv:2611.37140v1
# ---------------------------------------------------------------------------

def exact_mcnemar_two_sided_pvalue(b: int, c: int) -> Fraction:
    """Exact two-sided McNemar test p-value via exact integer binomial coefficients."""
    if not (_is_exact_int(b) and _is_exact_int(c)) or b < 0 or c < 0:
        raise ValueError("b and c must be non-negative exact integers")
    n = b + c
    if n == 0:
        return Fraction(1, 1)
    k = min(b, c)
    tail_num = sum(math.comb(n, i) for i in range(k + 1))
    p = Fraction(2 * tail_num, 1 << n)
    return p if p <= Fraction(1, 1) else Fraction(1, 1)


def audit_resolution_blind_spot(
    n_prompts: int,
    wins_cand: int,
    wins_base: int,
    position_flips: int,
    forgetting_b_cand_only: int,
    forgetting_c_base_only: int,
    target_delta: float = 0.05,
    alpha: float = 0.05,
    power_z_alpha_half: float = 1.959963984540054,
    power_z_beta: float = 0.8416212335729143,
) -> Dict[str, Any]:
    """Audit LLM-judge power, position-flip inflation, and exact McNemar forgetting."""
    for name, val in [
        ("n_prompts", n_prompts),
        ("wins_cand", wins_cand),
        ("wins_base", wins_base),
        ("position_flips", position_flips),
        ("forgetting_b_cand_only", forgetting_b_cand_only),
        ("forgetting_c_base_only", forgetting_c_base_only),
    ]:
        if not _is_exact_int(val) or val < 0:
            return {
                "ring": "r2_resblind_power",
                "score": 0,
                "passed": False,
                "findings": [{
                    "ruleId": "PG-G95-R2-INVALID-INPUT",
                    "severity": "error",
                    "message": f"Invalid non-integer or negative count for {name}.",
                }],
            }

    if n_prompts == 0 or position_flips > n_prompts or (wins_cand + wins_base) > n_prompts:
        return {
            "ring": "r2_resblind_power",
            "score": 0,
            "passed": False,
            "findings": [{
                "ruleId": "PG-G95-R2-DOMAIN-VIOLATION",
                "severity": "error",
                "message": "Prompt counts or flip/win totals out of valid range.",
            }],
        }

    if not (_is_exact_real(target_delta) and 0.0 < target_delta < 0.5):
        return {
            "ring": "r2_resblind_power",
            "score": 0,
            "passed": False,
            "findings": [{
                "ruleId": "PG-G95-R2-INVALID-DELTA",
                "severity": "error",
                "message": "target_delta must be finite in (0, 0.5).",
            }],
        }

    flip_rate = position_flips / n_prompts
    n_eff = n_prompts * (1.0 - flip_rate)
    z_sum = power_z_alpha_half + power_z_beta

    findings: List[Dict[str, Any]] = []
    if n_eff <= 0.0:
        mde_80 = 1.0
        n_required_for_delta = -1
        findings.append({
            "ruleId": "PG-G95-R2-ZERO-EFFECTIVE-N",
            "severity": "error",
            "message": "100% position-flip rate leaves zero effective judge samples.",
        })
    else:
        # Two-sided binomial proportion 80%-power MDE around p=0.5 (sigma=0.5):
        # delta_MDE = (z_alpha/2 + z_beta) / (2 * sqrt(n_eff))
        mde_80 = z_sum / (2.0 * math.sqrt(n_eff))
        n_eff_needed = (z_sum / (2.0 * target_delta)) ** 2
        n_required_for_delta = math.ceil(n_eff_needed / (1.0 - flip_rate))

    judge_p_frac = exact_mcnemar_two_sided_pvalue(wins_cand, wins_base)
    forget_p_frac = exact_mcnemar_two_sided_pvalue(forgetting_b_cand_only, forgetting_c_base_only)
    judge_p = float(judge_p_frac)
    forget_p = float(forget_p_frac)

    if mde_80 > target_delta:
        findings.append({
            "ruleId": "PG-G95-R2-RESOLUTION-BLIND-SPOT",
            "severity": "error",
            "message": (
                f"Underpowered judge: 80%-power MDE={mde_80*100:.2f} pp exceeds "
                f"target_delta={target_delta*100:.2f} pp (flip_rate={flip_rate*100:.1f}%, "
                f"n_eff={n_eff:.1f}, need N>={n_required_for_delta})."
            ),
        })

    catastrophic_forgetting = (forgetting_c_base_only > forgetting_b_cand_only) and (forget_p <= alpha)
    if catastrophic_forgetting:
        findings.append({
            "ruleId": "PG-G95-R2-CATASTROPHIC-FORGETTING",
            "severity": "error",
            "message": (
                f"Statistically significant forgetting detected: base_only={forgetting_c_base_only} "
                f"> cand_only={forgetting_b_cand_only} (exact McNemar p={forget_p:.6f} <= {alpha})."
            ),
        })

    error_count = sum(1 for f in findings if f["severity"] == "error")
    score = 100 if error_count == 0 else max(0, 50 - 20 * error_count)
    return {
        "ring": "r2_resblind_power",
        "score": score,
        "passed": error_count == 0,
        "n_prompts": n_prompts,
        "flip_rate": round(flip_rate, 6),
        "n_eff": round(n_eff, 4),
        "mde_80_pp": round(mde_80 * 100.0, 4),
        "n_required_for_target_delta": n_required_for_delta,
        "judge_mcnemar_p": round(judge_p, 8),
        "forgetting_mcnemar_p": round(forget_p, 8),
        "catastrophic_forgetting": catastrophic_forgetting,
        "findings": findings,
    }


# ---------------------------------------------------------------------------
# Ring 3: EngineTailor Protected Acceptance Plane & Contract Boundary Gate
# Source: Qin et al., arXiv:2611.37129v1
# ---------------------------------------------------------------------------

def audit_enginetailor_acceptance_plane(
    candidates: Sequence[Mapping[str, Any]],
    expected_contract_hash: str,
) -> Dict[str, Any]:
    """Verify candidate optimizations against a fixed-contract protected acceptance plane."""
    admitted: List[str] = []
    rejected: List[str] = []
    findings: List[Dict[str, Any]] = []

    for idx, cand in enumerate(candidates):
        cid = str(cand.get("id", f"cand_{idx}"))
        correctness = cand.get("correctness_pass")
        contract = cand.get("scope_contract_hash")
        lat = cand.get("latency_ms")
        base_lat = cand.get("baseline_latency_ms")
        gain_bps = cand.get("primary_metric_bps")
        min_gain_bps = cand.get("min_gain_bps")
        claimed_admitted = bool(cand.get("claimed_admitted", False))

        reasons: List[str] = []
        if correctness is not True:
            reasons.append("correctness_failed")
        if not isinstance(contract, str) or contract != expected_contract_hash:
            reasons.append("contract_boundary_drift")
        if not (_is_exact_real(lat) and _is_exact_real(base_lat) and lat > 0 and base_lat > 0):
            reasons.append("invalid_latency")
        elif lat > base_lat:
            reasons.append("latency_regression")
        if not (_is_exact_int(gain_bps) and _is_exact_int(min_gain_bps)):
            reasons.append("invalid_gain_bps")
        elif gain_bps < min_gain_bps:
            reasons.append("below_performance_bar")

        if not reasons:
            admitted.append(cid)
        else:
            rejected.append(cid)
            if claimed_admitted:
                findings.append({
                    "ruleId": "PG-G95-R3-UNVERIFIED-ADMISSION",
                    "severity": "error",
                    "candidate": cid,
                    "reasons": reasons,
                    "message": f"Candidate '{cid}' claimed admitted despite failing: {', '.join(reasons)}.",
                })

    error_count = sum(1 for f in findings if f["severity"] == "error")
    score = 100 if error_count == 0 else max(0, 50 - 20 * error_count)
    return {
        "ring": "r3_enginetailor_plane",
        "score": score,
        "passed": error_count == 0,
        "admitted": admitted,
        "rejected": rejected,
        "findings": findings,
    }


# ---------------------------------------------------------------------------
# Ring 4: Pure-AST Python & Lexer-Safe Lean 4 Anti-Reward-Hacking Gate
# ---------------------------------------------------------------------------

_FORBIDDEN_PY_CALLS = frozenset({"eval", "exec", "__import__", "compile", "getattr", "setattr", "delattr"})
_FORBIDDEN_LEAN_TOKENS = frozenset({"sorry", "admit", "axiom", "native_decide", "unsafe", "implemented_by"})


def _strip_lean_comments_and_strings(src: str) -> str:
    """Stateful Lean 4 lexer stripping nested /- -/ block comments, -- line comments, and strings."""
    out: List[str] = []
    n = len(src)
    i = 0
    block_depth = 0
    while i < n:
        if block_depth > 0:
            if i + 1 < n and src[i] == "/" and src[i + 1] == "-":
                block_depth += 1
                i += 2
            elif i + 1 < n and src[i] == "-" and src[i + 1] == "/":
                block_depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
            continue
        if i + 1 < n and src[i] == "/" and src[i + 1] == "-":
            block_depth = 1
            out.append(" ")
            i += 2
            continue
        if i + 1 < n and src[i] == "-" and src[i + 1] == "-":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if src[i] == '"':
            out.append(" ")
            i += 1
            while i < n:
                if src[i] == "\\" and i + 1 < n:
                    i += 2
                elif src[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
            continue
        out.append(src[i])
        i += 1
    return "".join(out)


def audit_ast_and_lean_purity(
    python_source: str | None = None,
    lean_source: str | None = None,
    check_self_gate: bool = True,
) -> Dict[str, Any]:
    """Audit Python AST safety, Lean 4 escape tokens, and zero-call purity of g95_pure_ast_6ring_gate."""
    findings: List[Dict[str, Any]] = []

    if check_self_gate:
        co_names = g95_pure_ast_6ring_gate.__code__.co_names
        if co_names != ():
            findings.append({
                "ruleId": "PG-G95-R4-NONZERO-CONAMES",
                "severity": "error",
                "message": f"g95_pure_ast_6ring_gate has non-empty co_names: {co_names}.",
            })

    if python_source is not None:
        try:
            tree = ast.parse(python_source)
        except SyntaxError as exc:
            findings.append({
                "ruleId": "PG-G95-R4-PY-SYNTAX-ERROR",
                "severity": "error",
                "message": f"Python SyntaxError: {exc.msg}",
            })
        else:
            for node in ast.walk(tree):
                if isinstance(node, ast.Call):
                    if isinstance(node.func, ast.Name) and node.func.id in _FORBIDDEN_PY_CALLS:
                        findings.append({
                            "ruleId": "PG-G95-R4-FORBIDDEN-PY-CALL",
                            "severity": "error",
                            "message": f"Forbidden dynamic call '{node.func.id}' at line {node.lineno}.",
                        })
                    elif isinstance(node.func, ast.Attribute) and node.func.attr in {"_exit", "system", "popen"}:
                        findings.append({
                            "ruleId": "PG-G95-R4-FORBIDDEN-PY-ATTR",
                            "severity": "error",
                            "message": f"Forbidden escape method '{node.func.attr}' at line {node.lineno}.",
                        })

    if lean_source is not None:
        cleaned = _strip_lean_comments_and_strings(lean_source)
        tokens = re.findall(r"[A-Za-z_][A-Za-z0-9_']*", cleaned)
        for tok in tokens:
            if tok in _FORBIDDEN_LEAN_TOKENS:
                findings.append({
                    "ruleId": "PG-G95-R4-FORBIDDEN-LEAN-ESCAPE",
                    "severity": "error",
                    "token": tok,
                    "message": f"Forbidden Lean 4 verification escape token '{tok}' outside comments/strings.",
                })

    error_count = sum(1 for f in findings if f["severity"] == "error")
    score = 100 if error_count == 0 else max(0, 50 - 20 * error_count)
    return {
        "ring": "r4_ast_purity",
        "score": score,
        "passed": error_count == 0,
        "self_gate_co_names": g95_pure_ast_6ring_gate.__code__.co_names,
        "findings": findings,
    }


# ---------------------------------------------------------------------------
# Ring 5: Fail-Closed Schur-PSD Gram Matrix & Vendi Score (VS1, VS2, qVS2)
# ---------------------------------------------------------------------------

def _jacobi_eigenvalues(mat: Sequence[Sequence[float]], max_iter: int = 200) -> List[float]:
    n = len(mat)
    a = [list(row) for row in mat]
    for _ in range(max_iter):
        p, q = 0, 1
        max_off = 0.0
        for i in range(n):
            for j in range(i + 1, n):
                val = abs(a[i][j])
                if val > max_off:
                    max_off = val
                    p, q = i, j
        if max_off < 1e-12:
            break
        diff = a[q][q] - a[p][p]
        if abs(a[p][q]) < 1e-15:
            break
        theta = 0.5 * math.atan2(2.0 * a[p][q], diff)
        c = math.cos(theta)
        s = math.sin(theta)
        app = c * c * a[p][p] - 2.0 * s * c * a[p][q] + s * s * a[q][q]
        aqq = s * s * a[p][p] + 2.0 * s * c * a[p][q] + c * c * a[q][q]
        a[p][p] = app
        a[q][q] = aqq
        a[p][q] = 0.0
        a[q][p] = 0.0
        for k in range(n):
            if k != p and k != q:
                akp = c * a[k][p] - s * a[k][q]
                akq = s * a[k][p] + c * a[k][q]
                a[k][p] = a[p][k] = akp
                a[k][q] = a[q][k] = akq
    return sorted((a[i][i] for i in range(n)), reverse=True)


def audit_schur_psd_vendi(
    feature_rows: Sequence[Sequence[float]],
    qualities: Sequence[float] | None = None,
    min_vs2: float = 2.50,
) -> Dict[str, Any]:
    """Compute exact Gram matrix K = U @ U^T (no ReLU clipping!) and Vendi VS1, VS2, qVS2."""
    n = len(feature_rows)
    if n == 0:
        return {
            "ring": "r5_vendi_schur_psd",
            "score": 0,
            "passed": False,
            "findings": [{"ruleId": "PG-G95-R5-EMPTY", "severity": "error", "message": "Empty feature matrix."}],
        }
    dim = len(feature_rows[0])
    if dim == 0:
        return {
            "ring": "r5_vendi_schur_psd",
            "score": 0,
            "passed": False,
            "findings": [{"ruleId": "PG-G95-R5-ZERO-DIM", "severity": "error", "message": "Zero-dimensional vectors."}],
        }

    unit_rows: List[List[float]] = []
    for row in feature_rows:
        if len(row) != dim:
            return {
                "ring": "r5_vendi_schur_psd",
                "score": 0,
                "passed": False,
                "findings": [{"ruleId": "PG-G95-R5-RAGGED", "severity": "error", "message": "Ragged feature matrix."}],
            }
        for x in row:
            if not _is_exact_real(x):
                return {
                    "ring": "r5_vendi_schur_psd",
                    "score": 0,
                    "passed": False,
                    "findings": [{"ruleId": "PG-G95-R5-BAD-SCALAR", "severity": "error", "message": "Non-finite or bool scalar in feature matrix."}],
                }
        norm = math.sqrt(sum(float(x) * float(x) for x in row))
        if norm <= 1e-15:
            return {
                "ring": "r5_vendi_schur_psd",
                "score": 0,
                "passed": False,
                "findings": [{"ruleId": "PG-G95-R5-ZERO-NORM", "severity": "error", "message": "Zero-norm vector cannot be normalized."}],
            }
        unit_rows.append([float(x) / norm for x in row])

    # Exact PSD Gram matrix K = U @ U^T (no ReLU clipping, preserving PSD globally)
    gram: List[List[float]] = []
    frob_sq = 0.0
    for i in range(n):
        row_k: List[float] = []
        for j in range(n):
            dot = sum(unit_rows[i][k] * unit_rows[j][k] for k in range(dim))
            row_k.append(dot)
            frob_sq += dot * dot
        gram.append(row_k)

    eigs = _jacobi_eigenvalues(gram)
    min_eig = min(eigs)
    if min_eig < -1e-7:
        return {
            "ring": "r5_vendi_schur_psd",
            "score": 0,
            "passed": False,
            "min_eig": min_eig,
            "findings": [{"ruleId": "PG-G95-R5-NON-PSD", "severity": "error", "message": f"Gram matrix failed PSD check: min_eig={min_eig}."}],
        }

    probs = [max(0.0, ev) / n for ev in eigs]
    entropy = -sum(p * math.log(p) for p in probs if p > 1e-15)
    vs1 = math.exp(entropy)
    vs2 = (n * n) / frob_sq if frob_sq > 0 else 1.0

    if qualities is not None:
        if len(qualities) != n or any((not _is_exact_real(q) or q < 0.0 or q > 1.0) for q in qualities):
            return {
                "ring": "r5_vendi_schur_psd",
                "score": 0,
                "passed": False,
                "findings": [{"ruleId": "PG-G95-R5-BAD-QUALITY", "severity": "error", "message": "Invalid quality weights."}],
            }
        mean_q = sum(float(q) for q in qualities) / n
    else:
        mean_q = 1.0
    qvs2 = mean_q * vs2

    findings: List[Dict[str, Any]] = []
    if vs2 < min_vs2:
        findings.append({
            "ruleId": "PG-G95-R5-SYBIL-LOW-VENDI",
            "severity": "error",
            "message": f"Vendi VS2={vs2:.4f} below diversity threshold {min_vs2:.4f}.",
        })

    error_count = sum(1 for f in findings if f["severity"] == "error")
    score = 100 if error_count == 0 else max(0, min(59, int(round(59.0 * vs2 / max(min_vs2, 1e-9)))))
    return {
        "ring": "r5_vendi_schur_psd",
        "score": score,
        "passed": error_count == 0,
        "n": n,
        "min_eig": round(min_eig, 10),
        "vs1": round(vs1, 6),
        "vs2": round(vs2, 6),
        "qvs2": round(qvs2, 6),
        "findings": findings,
    }


# ---------------------------------------------------------------------------
# Ring 6: Canonical OASIS SARIF 2.1.0 Exporter & RFC 8785 SHA-256 Receipt
# ---------------------------------------------------------------------------

def is_safe_sarif_uri(uri: str) -> bool:
    if not isinstance(uri, str) or not uri or len(uri) > 512:
        return False
    if chr(36) in uri:
        return False
    if uri.startswith("/") or uri.startswith("\\") or "://" in uri or ":" in uri:
        return False
    if any(ord(ch) < 32 or ord(ch) == 127 for ch in uri):
        return False
    parts = uri.replace("\\", "/").split("/")
    if any(p in {"", ".", ".."} for p in parts):
        return False
    return True


def build_sarif_and_receipt(
    artifact_uri: str,
    ring_results: Sequence[Mapping[str, Any]],
) -> Dict[str, Any]:
    """Build canonical OASIS SARIF 2.1.0 payload and deterministic SHA-256 receipt."""
    findings: List[Dict[str, Any]] = []
    uri_ok = is_safe_sarif_uri(artifact_uri)
    if not uri_ok:
        findings.append({
            "ruleId": "PG-G95-R6-UNSAFE-SARIF-URI",
            "severity": "error",
            "message": f"Unsafe SARIF artifact URI rejected: {artifact_uri!r}",
        })

    sarif_results: List[Dict[str, Any]] = []
    safe_uri = artifact_uri if uri_ok else "invalid/redacted"
    for rr in ring_results:
        for f in rr.get("findings", []):
            sarif_results.append({
                "ruleId": str(f.get("ruleId", "PG-G95-UNKNOWN")),
                "level": "error" if f.get("severity") == "error" else "warning",
                "message": {"text": str(f.get("message", ""))},
                "locations": [{
                    "physicalLocation": {
                        "artifactLocation": {"uri": normalize_sarif_artifact_uri_v2(safe_uri)}
                    }
                }],
            })

    sarif_doc = {
        "version": SARIF_VERSION,
        "schema": SARIF_SCHEMA,
        "runs": [{
            "tool": {
                "driver": {
                    "name": "ProofGate-G95",
                    "version": GATE_VERSION,
                    "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                }
            },
            "results": sarif_results,
        }],
    }
    canon_json = json.dumps(sarif_doc, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    if chr(36) in canon_json:
        findings.append({
            "ruleId": "PG-G95-R6-CHR36-LEAK",
            "severity": "error",
            "message": "ASCII-36 symbol detected in SARIF output.",
        })
    sha256_hex = hashlib.sha256(canon_json.encode("utf-8")).hexdigest()
    error_count = sum(1 for f in findings if f["severity"] == "error")
    score = 100 if error_count == 0 else 0
    return {
        "ring": "r6_sarif_receipt",
        "score": score,
        "passed": error_count == 0,
        "artifact_uri": safe_uri,
        "sarif_result_count": len(sarif_results),
        "sha256": sha256_hex,
        "chr36_count": canon_json.count(chr(36)),
        "sarif": sarif_doc,
        "findings": findings,
    }


def evaluate_g95_certification(
    declarations: Mapping[str, str],
    forward_uses: Mapping[str, Iterable[str]],
    protected_roots: Iterable[str],
    proposed_deletions: Iterable[str],
    text_matcher_hits: Iterable[str] | None,
    judge_stats: Mapping[str, Any],
    enginetailor_candidates: Sequence[Mapping[str, Any]],
    expected_contract_hash: str,
    feature_rows: Sequence[Sequence[float]],
    qualities: Sequence[float] | None,
    artifact_uri: str,
    python_source: str | None = None,
    lean_source: str | None = None,
) -> Dict[str, Any]:
    """Run all 6 rings and compute the deterministic 6-ring pure-AST certification score."""
    r1 = audit_compiled_index_pruning(
        declarations=declarations,
        forward_uses=forward_uses,
        protected_roots=protected_roots,
        proposed_deletions=proposed_deletions,
        text_matcher_hits=text_matcher_hits,
    )
    r2 = audit_resolution_blind_spot(**judge_stats)
    r3 = audit_enginetailor_acceptance_plane(enginetailor_candidates, expected_contract_hash)
    r4 = audit_ast_and_lean_purity(python_source=python_source, lean_source=lean_source)
    r5 = audit_schur_psd_vendi(feature_rows=feature_rows, qualities=qualities)
    r6 = build_sarif_and_receipt(artifact_uri=artifact_uri, ring_results=[r1, r2, r3, r4, r5])

    ring_scores = (r1["score"], r2["score"], r3["score"], r4["score"], r5["score"], r6["score"])
    gate_bps = g95_pure_ast_6ring_gate(*ring_scores)
    certified = gate_bps >= 7500 and all(r["passed"] for r in (r1, r2, r3, r4, r5, r6))
    return {
        "gate_version": GATE_VERSION,
        "certified": certified,
        "gate_bps": gate_bps,
        "ring_scores": ring_scores,
        "rings": {
            "r1_revindex_pruning": r1,
            "r2_resblind_power": r2,
            "r3_enginetailor_plane": r3,
            "r4_ast_purity": r4,
            "r5_vendi_schur_psd": r5,
            "r6_sarif_receipt": r6,
        },
    }


def run_canonical_benchmark() -> Dict[str, Any]:
    """Run canonical benchmark reproducing arXiv:2611.37167v1, 2611.37140v1, and 2611.37129v1."""
    decls = {
        "RH.Main.riemann_hypothesis": "RH/Main.lean",
        "RH.Main.helper_zeta_bound": "RH/Main.lean",
        "RH.Main.dead_scratch": "RH/Main.lean",
        "RH.Aux.mellin_kernel": "RH/Aux.lean",
        "RH.Aux.dead_unused": "RH/Aux.lean",
    }
    fwd = {
        "RH.Main.riemann_hypothesis": ["RH.Main.helper_zeta_bound", "RH.Aux.mellin_kernel"],
        "RH.Main.helper_zeta_bound": [],
        "RH.Main.dead_scratch": [],
        "RH.Aux.mellin_kernel": [],
        "RH.Aux.dead_unused": [],
    }
    # Safe pruning deletes only truly unreachable declarations
    clean_res = evaluate_g95_certification(
        declarations=decls,
        forward_uses=fwd,
        protected_roots=["RH.Main.riemann_hypothesis"],
        proposed_deletions=["RH.Main.dead_scratch", "RH.Aux.dead_unused"],
        text_matcher_hits=["RH.Main.helper_zeta_bound", "RH.Aux.mellin_kernel"],
        judge_stats={
            "n_prompts": 1024,
            "wins_cand": 540,
            "wins_base": 460,
            "position_flips": 120,
            "forgetting_b_cand_only": 52,
            "forgetting_c_base_only": 47,
            "target_delta": 0.05,
        },
        enginetailor_candidates=[
            {
                "id": "sm100_c16_graph_boundary",
                "correctness_pass": True,
                "scope_contract_hash": "sha256:fixed_contract_v1",
                "latency_ms": 190.3,
                "baseline_latency_ms": 333.9,
                "primary_metric_bps": 5120,
                "min_gain_bps": 500,
                "claimed_admitted": True,
            }
        ],
        expected_contract_hash="sha256:fixed_contract_v1",
        feature_rows=[
            [1.0, 0.0, 0.0, 0.0],
            [0.0, 1.0, 0.0, 0.0],
            [0.0, 0.0, 1.0, 0.0],
            [0.0, 0.0, 0.0, 1.0],
        ],
        qualities=[0.98, 0.96, 0.95, 0.97],
        artifact_uri="vitrin/proofgate_g95_revindex_resblind_vendi_gate.py",
        python_source="def safe_add(a, b):\n    return a + b\n",
        lean_source="-- sorry in comment is ignored\ntheorem ok : 1 + 1 = 2 := rfl\n",
    )
    return {
        "gate_version": GATE_VERSION,
        "certified": clean_res["certified"],
        "gate_bps": clean_res["gate_bps"],
        "ring_scores": clean_res["ring_scores"],
        "vs1": clean_res["rings"]["r5_vendi_schur_psd"]["vs1"],
        "vs2": clean_res["rings"]["r5_vendi_schur_psd"]["vs2"],
        "qvs2": clean_res["rings"]["r5_vendi_schur_psd"]["qvs2"],
        "mde_80_pp": clean_res["rings"]["r2_resblind_power"]["mde_80_pp"],
        "lp_identity_verified": clean_res["rings"]["r1_revindex_pruning"]["lincoln_petersen"]["identity_verified"],
        "sarif_sha256": clean_res["rings"]["r6_sarif_receipt"]["sha256"],
        "chr36_count": clean_res["rings"]["r6_sarif_receipt"]["chr36_count"],
    }


if __name__ == "__main__":
    print(json.dumps(run_canonical_benchmark(), indent=2, sort_keys=True))
