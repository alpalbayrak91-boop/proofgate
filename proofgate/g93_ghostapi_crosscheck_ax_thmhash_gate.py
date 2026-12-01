# SPDX-License-Identifier: MIT
"""ProofGate G93: GhostAPI-V Bidirectional Migration Contracts + CrossCheck Tropical Cost Certificates + AX/CAFE(S) Context Health + Modulo-Binder-Permutation Theorem Hashing + Schur-PSD Vendi Gate.

Grounded in four November 2026 arXiv papers and Vendi Score:
- GhostAPI-V (arXiv:2611.33396v1, Zhang, Liu, Gao, 2026-11-24)
- DevEx is for Humans, AX is for Agents / CAFE(S) (arXiv:2611.33480v1, Fu, Beitler, Houck, 2026-11-24)
- CrossCheck I & II (arXiv:2611.31430v1, arXiv:2611.31449v1, Dall'Olio, 2026-11-23)
- Hashing Theorems Modulo Rewrites and Binder Permutation (arXiv:2611.29603v1, Lessmann et al., 2026-11-22)
- Vendi Score (arXiv:2210.02410, Friedman & Dieng, 2022)

Avoids DEADEND-K4-G69-V1-RELUCOS-NONPSD-RAWPDG-CONE-20261129 by using a strictly
Schur-PSD Hadamard kernel (0.5 * (1 + <u_i, u_j>) * exp(-gamma * ||z_i - z_j||^2)).
Zero currency symbols (chr(36) == 0).
"""
from __future__ import annotations

import ast
import dataclasses
import hashlib
import inspect
import math
import re
from typing import Any, Callable, Dict, Iterable, List, Mapping, Sequence, Tuple


@dataclasses.dataclass(frozen=True)
class GhostApiAuditResult:
    required_present: Tuple[str, ...]
    required_missing: Tuple[str, ...]
    forbidden_present: Tuple[str, ...]
    symbolic_behavioral_disagreement: bool
    contract_passed: bool
    score: int


@dataclasses.dataclass(frozen=True)
class CrossCheckStep:
    step_id: str
    potential_before: int
    potential_after: int
    step_cost: int
    farkas_multipliers: Tuple[int, ...]
    allocates_or_throws: bool = False


@dataclasses.dataclass(frozen=True)
class CrossCheckAuditResult:
    total_cost_bound: int
    budget_limit: int
    failed_steps: Tuple[str, ...]
    tropical_max_branch: int
    certified: bool
    score: int


@dataclasses.dataclass(frozen=True)
class AxCafesAuditResult:
    clarity: int
    actionability: int
    fidelity: int
    efficiency: int
    security_passed: bool
    token_bloat_ratio: float
    mean_cafe: float
    score: int


@dataclasses.dataclass(frozen=True)
class TheoremHashAuditResult:
    total_items: int
    unique_canonical_hashes: int
    duplicate_clusters: Tuple[Tuple[str, ...], ...]
    dedup_ratio: float
    score: int


@dataclasses.dataclass(frozen=True)
class SchurVendiResult:
    vs_1: float
    vs_2: float
    min_eigenvalue: float
    is_psd: bool
    score: int


def _extract_ast_symbols(source_code: str) -> Tuple[set[str], set[str]]:
    """Extract referenced names, dotted attributes, and import targets from Python AST."""
    tree = ast.parse(source_code)
    names: set[str] = set()
    dotted: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Name):
            names.add(node.id)
        elif isinstance(node, ast.Attribute):
            parts: List[str] = [node.attr]
            cur = node.value
            while isinstance(cur, ast.Attribute):
                parts.append(cur.attr)
                cur = cur.value
            if isinstance(cur, ast.Name):
                parts.append(cur.id)
            parts.reverse()
            dotted.add(".".join(parts))
            names.add(node.attr)
        elif isinstance(node, ast.Import):
            for alias in node.names:
                names.add(alias.name)
                dotted.add(alias.name)
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            for alias in node.names:
                names.add(alias.name)
                if mod:
                    dotted.add(f"{mod}.{alias.name}")
    return names, dotted


def audit_ghostapi_bidirectional_contract(
    candidate_source: str,
    required_target_symbols: Sequence[str],
    forbidden_legacy_symbols: Sequence[str],
    hidden_tests_passed: int,
    hidden_tests_total: int,
) -> GhostApiAuditResult:
    """Audit a migration candidate against a GhostAPI-V bidirectional temporal contract."""
    if hidden_tests_total < 0 or hidden_tests_passed < 0 or hidden_tests_passed > hidden_tests_total:
        raise ValueError("invalid hidden test counts")
    names, dotted = _extract_ast_symbols(candidate_source)
    all_syms = names | dotted

    req_present = tuple(s for s in required_target_symbols if s in all_syms)
    req_missing = tuple(s for s in required_target_symbols if s not in all_syms)
    forb_present = tuple(s for s in forbidden_legacy_symbols if s in all_syms)

    static_ok = (len(req_missing) == 0) and (len(forb_present) == 0)
    behavioral_ok = (hidden_tests_total > 0) and (hidden_tests_passed == hidden_tests_total)
    disagreement = static_ok and (not behavioral_ok)
    contract_passed = static_ok and behavioral_ok

    if contract_passed:
        score = 100
    else:
        total_obligations = max(1, len(required_target_symbols) + len(forbidden_legacy_symbols))
        satisfied = len(req_present) + (len(forbidden_legacy_symbols) - len(forb_present))
        static_part = int(round(55.0 * (satisfied / total_obligations)))
        beh_ratio = (hidden_tests_passed / hidden_tests_total) if hidden_tests_total > 0 else 0.0
        beh_part = int(round(35.0 * beh_ratio))
        penalty = 20 if len(forb_present) > 0 else 0
        penalty += 15 if disagreement else 0
        score = max(0, min(59, static_part + beh_part - penalty))

    return GhostApiAuditResult(
        required_present=req_present,
        required_missing=req_missing,
        forbidden_present=forb_present,
        symbolic_behavioral_disagreement=disagreement,
        contract_passed=contract_passed,
        score=score,
    )


def audit_crosscheck_tropical_cert(
    steps: Sequence[CrossCheckStep],
    branch_costs: Sequence[int],
    budget_limit: int,
) -> CrossCheckAuditResult:
    """Integer-arithmetic-only CrossCheck I/II cost-certificate validator."""
    if budget_limit < 0:
        raise ValueError("budget_limit must be non-negative")
    failed: List[str] = []
    total_cost = 0
    for st in steps:
        if st.allocates_or_throws:
            failed.append(f"{st.step_id}:alloc_or_throw")
            continue
        if st.step_cost < 0:
            failed.append(f"{st.step_id}:negative_cost")
            continue
        if any(m < 0 for m in st.farkas_multipliers):
            failed.append(f"{st.step_id}:negative_farkas")
            continue
        if st.potential_before < 0 or st.potential_after < 0:
            failed.append(f"{st.step_id}:negative_potential")
            continue
        # Affine ranking potential decrease invariant: Phi(after) + step_cost <= Phi(before)
        if st.potential_after + st.step_cost > st.potential_before:
            failed.append(f"{st.step_id}:potential_violation")
            continue
        total_cost += st.step_cost

    # Tropical (max, +) envelope across parallel/conditional branches
    if any(c < 0 for c in branch_costs):
        failed.append("branch:negative_cost")
        tropical_max = 0
    else:
        tropical_max = max(branch_costs) if branch_costs else 0

    total_bound = total_cost + tropical_max
    if total_bound > budget_limit:
        failed.append("budget:exceeded")

    certified = (len(failed) == 0) and (len(steps) > 0)
    if certified:
        headroom = (budget_limit - total_bound) / max(1, budget_limit)
        score = min(100, 80 + int(round(20.0 * headroom)))
    else:
        valid_ratio = (len(steps) - len(failed)) / max(1, len(steps))
        score = max(0, min(55, int(round(50.0 * max(0.0, valid_ratio)))))

    return CrossCheckAuditResult(
        total_cost_bound=total_bound,
        budget_limit=budget_limit,
        failed_steps=tuple(failed),
        tropical_max_branch=tropical_max,
        certified=certified,
        score=score,
    )


def audit_ax_cafes_context_health(
    clarity: int,
    actionability: int,
    fidelity: int,
    efficiency: int,
    security_passed: bool,
    tokens_used: int,
    baseline_tokens: int,
) -> AxCafesAuditResult:
    """Audit Agent Experience (AX) CAFE(S) dimensions with Security as a hard fail-closed gate."""
    dims = (clarity, actionability, fidelity, efficiency)
    for d in dims:
        if not isinstance(d, int) or isinstance(d, bool) or d < 1 or d > 5:
            raise ValueError("CAFE dimensions must be integers in [1, 5]")
    if baseline_tokens <= 0 or tokens_used < 0:
        raise ValueError("invalid token counts")

    bloat = (tokens_used - baseline_tokens) / float(baseline_tokens)
    mean_cafe = sum(dims) / 4.0

    if not security_passed:
        score = 0
    else:
        # Map mean CAFE [1..5] -> [20..100], penalize token bloat >= 0.91 (paper mean +91%)
        raw = int(round(mean_cafe * 20.0))
        if bloat >= 0.91:
            raw -= 35
        elif bloat > 0.35:
            raw -= int(round((bloat - 0.35) * 40.0))
        score = max(0, min(100, raw))

    return AxCafesAuditResult(
        clarity=clarity,
        actionability=actionability,
        fidelity=fidelity,
        efficiency=efficiency,
        security_passed=security_passed,
        token_bloat_ratio=round(bloat, 6),
        mean_cafe=round(mean_cafe, 4),
        score=score,
    )


_BINDER_RE = re.compile(r"\(\s*([A-Za-z_][A-Za-z0-9_]*)\s*:\s*([^()]+?)\s*\)")


def canonical_theorem_ast_hash(signature: str) -> str:
    """Hash a theorem/function signature modulo binder renaming, permutation, and currying."""
    cleaned = " ".join(signature.strip().split())
    if ":=" in cleaned:
        cleaned = cleaned.split(":=", 1)[0].strip()
    if "->" in cleaned and ":" not in cleaned:
        parts = [p.strip() for p in cleaned.split("->")]
        args = sorted(parts[:-1])
        ret = parts[-1]
        canon = f"ARGS[{','.join(args)}]=>RET[{ret}]"
        return hashlib.sha256(canon.encode("utf-8")).hexdigest()[:16]

    binders = _BINDER_RE.findall(cleaned)
    body = _BINDER_RE.sub("", cleaned)
    if ":" in body:
        body = body.split(":", 1)[1].strip()
    # Normalize curried arrow chains in body by flattening leading hypotheses
    arrow_parts = [p.strip() for p in body.split("->")]
    if len(arrow_parts) > 1:
        hyps = arrow_parts[:-1]
        conclusion = arrow_parts[-1]
    else:
        hyps = []
        conclusion = body

    # Alpha-normalize binder names by sorting on type signature first
    binder_types = sorted(t.strip() for _, t in binders)
    name_map: Dict[str, str] = {}
    for idx, (bname, _) in enumerate(sorted(binders, key=lambda kv: (kv[1].strip(), kv[0]))):
        name_map[bname] = f"v{idx}"

    def _alpha_sub(expr: str) -> str:
        out = expr
        for orig, repl in sorted(name_map.items(), key=lambda kv: -len(kv[0])):
            out = re.sub(rf"\b{re.escape(orig)}\b", repl, out)
        return " ".join(out.split())

    norm_hyps = sorted(_alpha_sub(h) for h in hyps if h)
    norm_conc = _alpha_sub(conclusion)
    canon = f"B[{';'.join(binder_types)}]|H[{';'.join(norm_hyps)}]|C[{norm_conc}]"
    return hashlib.sha256(canon.encode("utf-8")).hexdigest()[:16]


def detect_binder_permutation_duplicates(
    named_signatures: Mapping[str, str],
) -> TheoremHashAuditResult:
    """Group declarations sharing the same canonical modulo-rewrite/binder-permutation hash."""
    buckets: Dict[str, List[str]] = {}
    for name, sig in named_signatures.items():
        h = canonical_theorem_ast_hash(sig)
        buckets.setdefault(h, []).append(name)

    clusters = tuple(tuple(sorted(v)) for v in buckets.values() if len(v) > 1)
    total = len(named_signatures)
    unique = len(buckets)
    ratio = (unique / float(total)) if total > 0 else 0.0
    score = int(round(100.0 * ratio))
    return TheoremHashAuditResult(
        total_items=total,
        unique_canonical_hashes=unique,
        duplicate_clusters=clusters,
        dedup_ratio=round(ratio, 6),
        score=score,
    )


def _jacobi_eigenvalues(matrix: Sequence[Sequence[float]], max_iter: int = 200) -> List[float]:
    """Pure-Python symmetric Jacobi eigenvalue solver (zero numpy dependency)."""
    n = len(matrix)
    if n == 0:
        return []
    a = [[float(matrix[i][j]) for j in range(n)] for i in range(n)]
    for _ in range(max_iter * max(1, n)):
        max_val = 0.0
        p, q = 0, 1
        for i in range(n):
            for j in range(i + 1, n):
                v = abs(a[i][j])
                if v > max_val:
                    max_val = v
                    p, q = i, j
        if max_val < 1e-12:
            break
        diff = a[q][q] - a[p][p]
        if abs(a[p][q]) < 1e-15:
            continue
        theta = 0.5 * math.atan2(2.0 * a[p][q], diff)
        c = math.cos(theta)
        s = math.sin(theta)
        app, aqq, apq = a[p][p], a[q][q], a[p][q]
        a[p][p] = c * c * app - 2.0 * s * c * apq + s * s * aqq
        a[q][q] = s * s * app + 2.0 * s * c * apq + c * c * aqq
        a[p][q] = 0.0
        a[q][p] = 0.0
        for k in range(n):
            if k != p and k != q:
                akp, akq = a[k][p], a[k][q]
                a[k][p] = c * akp - s * akq
                a[p][k] = a[k][p]
                a[k][q] = s * akp + c * akq
                a[q][k] = a[k][q]
    return sorted((a[i][i] for i in range(n)), reverse=True)


def schur_psd_vendi_diversity(
    vectors: Sequence[Sequence[float]],
    gamma: float = 0.5,
) -> SchurVendiResult:
    """Compute Schur-PSD Hadamard kernel Vendi Scores VS_1 and VS_2 (never ReLU-clipped cosine)."""
    n = len(vectors)
    if n == 0:
        return SchurVendiResult(vs_1=0.0, vs_2=0.0, min_eigenvalue=0.0, is_psd=True, score=0)
    if n == 1:
        return SchurVendiResult(vs_1=1.0, vs_2=1.0, min_eigenvalue=1.0, is_psd=True, score=25)
    if gamma < 0.0:
        raise ValueError("gamma must be non-negative")

    dim = len(vectors[0])
    normed: List[List[float]] = []
    for v in vectors:
        if len(v) != dim:
            raise ValueError("all vectors must have equal dimension")
        norm = math.sqrt(sum(float(x) * float(x) for x in v))
        if norm < 1e-12:
            normed.append([0.0] * dim)
        else:
            normed.append([float(x) / norm for x in v])

    # Schur product of two PSD kernels: K_cos+ = 0.5*(1 + <u_i,u_j>) and K_rbf = exp(-gamma*||u_i-u_j||^2)
    k_mat = [[0.0] * n for _ in range(n)]
    for i in range(n):
        k_mat[i][i] = 1.0
        for j in range(i + 1, n):
            dot = sum(normed[i][d] * normed[j][d] for d in range(dim))
            dot = max(-1.0, min(1.0, dot))
            sq_dist = sum((normed[i][d] - normed[j][d]) ** 2 for d in range(dim))
            val = 0.5 * (1.0 + dot) * math.exp(-gamma * sq_dist)
            k_mat[i][j] = val
            k_mat[j][i] = val

    eigs = _jacobi_eigenvalues(k_mat)
    min_eig = min(eigs)
    is_psd = min_eig >= -1e-9
    probs = [max(0.0, e) / float(n) for e in eigs]
    entropy = -sum(p * math.log(p) for p in probs if p > 1e-15)
    vs_1 = math.exp(entropy)
    sum_p2 = sum(p * p for p in probs)
    vs_2 = (1.0 / sum_p2) if sum_p2 > 1e-15 else 0.0

    # Map VS_1 >= 2.50 cleanly to [60..100]
    if vs_1 < 2.50:
        score = max(0, min(59, int(round(59.0 * (vs_1 / 2.50)))))
    else:
        span = max(1.0, float(n) - 2.50)
        frac = min(1.0, (vs_1 - 2.50) / span)
        score = min(100, 60 + int(round(40.0 * frac)))

    return SchurVendiResult(
        vs_1=round(vs_1, 6),
        vs_2=round(vs_2, 6),
        min_eigenvalue=round(min_eig, 9),
        is_psd=is_psd,
        score=score,
    )


def g93_pure_ast_6ring_gate(r0, r1, r2, r3, r4, r5):
    """Pure-AST zero-call (co_names == ()), zero-Try 6-ring cyclic supermodular gate.

    Domain: [60..100]^6 -> [7400..69800] bps.
    Penalties: bool -> -37500, non-int/out-of-range -> -33500, floor<60 -> -29800.
    """
    rings = (r0, r1, r2, r3, r4, r5)
    zero = 0
    for x in rings:
        if x is True or x is False:
            return -37500
    for x in rings:
        if x is None or ((x * zero) is not zero):
            return -33500
        if x < 0 or x > 100:
            return -33500
    for x in rings:
        if x < 60:
            return -29800
    d0 = r0 - 60
    d1 = r1 - 60
    d2 = r2 - 60
    d3 = r3 - 60
    d4 = r4 - 60
    d5 = r5 - 60
    linear = 180 * (d0 + d1 + d2 + d3 + d4 + d5)
    cyclic = 2 * (d0 * d1 + d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d0)
    return 7400 + linear + cyclic


def verify_pure_ast_zero_call(fn: Callable[..., Any]) -> Dict[str, Any]:
    """Verify that a gate function has co_names == (), zero ast.Call, and zero ast.Try."""
    src = inspect.getsource(fn)
    tree = ast.parse(src)
    calls = sum(1 for n in ast.walk(tree) if isinstance(n, ast.Call))
    tries = sum(1 for n in ast.walk(tree) if isinstance(n, ast.Try))
    co_names = fn.__code__.co_names
    return {
        "function": fn.__name__,
        "co_names": list(co_names),
        "ast_calls": calls,
        "ast_tries": tries,
        "passed": (len(co_names) == 0 and calls == 0 and tries == 0),
    }


def run_g93_full_audit(
    candidate_source: str,
    required_target_symbols: Sequence[str],
    forbidden_legacy_symbols: Sequence[str],
    hidden_tests_passed: int,
    hidden_tests_total: int,
    crosscheck_steps: Sequence[CrossCheckStep],
    crosscheck_branch_costs: Sequence[int],
    crosscheck_budget_limit: int,
    ax_clarity: int,
    ax_actionability: int,
    ax_fidelity: int,
    ax_efficiency: int,
    ax_security_passed: bool,
    ax_tokens_used: int,
    ax_baseline_tokens: int,
    theorem_signatures: Mapping[str, str],
    candidate_vectors: Sequence[Sequence[float]],
    lean_integrity_score: int = 100,
) -> Dict[str, Any]:
    """Run full ProofGate G93 certification pipeline across all 6 rings."""
    ghost = audit_ghostapi_bidirectional_contract(
        candidate_source=candidate_source,
        required_target_symbols=required_target_symbols,
        forbidden_legacy_symbols=forbidden_legacy_symbols,
        hidden_tests_passed=hidden_tests_passed,
        hidden_tests_total=hidden_tests_total,
    )
    cc = audit_crosscheck_tropical_cert(
        steps=crosscheck_steps,
        branch_costs=crosscheck_branch_costs,
        budget_limit=crosscheck_budget_limit,
    )
    ax = audit_ax_cafes_context_health(
        clarity=ax_clarity,
        actionability=ax_actionability,
        fidelity=ax_fidelity,
        efficiency=ax_efficiency,
        security_passed=ax_security_passed,
        tokens_used=ax_tokens_used,
        baseline_tokens=ax_baseline_tokens,
    )
    thm = detect_binder_permutation_duplicates(theorem_signatures)
    vendi = schur_psd_vendi_diversity(candidate_vectors)
    gate_bps = g93_pure_ast_6ring_gate(
        ghost.score, cc.score, ax.score, thm.score, vendi.score, lean_integrity_score
    )
    return {
        "gate": "ProofGate-G93",
        "rings": {
            "r0_ghostapi": ghost.score,
            "r1_crosscheck": cc.score,
            "r2_ax_cafes": ax.score,
            "r3_thmhash": thm.score,
            "r4_schur_vendi": vendi.score,
            "r5_lean_integrity": lean_integrity_score,
        },
        "gate_bps": gate_bps,
        "certified": gate_bps >= 7400,
        "ghostapi": dataclasses.asdict(ghost),
        "crosscheck": dataclasses.asdict(cc),
        "ax_cafes": dataclasses.asdict(ax),
        "thmhash": dataclasses.asdict(thm),
        "schur_vendi": dataclasses.asdict(vendi),
        "pure_ast_audit": verify_pure_ast_zero_call(g93_pure_ast_6ring_gate),
    }
