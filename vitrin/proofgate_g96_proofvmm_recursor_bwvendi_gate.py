# SPDX-License-Identifier: MIT
"""ProofGate G96: ProofVMM Compile-Faithfulness Gap, Recursor-Elimination Transport Audit,
and Bures-Wasserstein Spectral/Organizational Diversity Decomposition.

Grounded in three primary November 2026 arXiv papers and Vendi Score:
- ProofVMM: Gustas Mickus & Linas Petkevicius (2026-11-27), arXiv:2611.37742v1
- Recursor-Elimination / Trivially-True Predicate Audit: Eryk Schiller (2026-11-27), arXiv:2611.37492v1
- Bures-Wasserstein Geometric Decomposition: Jihyoung Yi & Zhou Wang (2026-11-27), arXiv:2611.36791v1
- Vendi Score: Dan Friedman & Adji Bousso Dieng (2022), arXiv:2210.02410
"""

from __future__ import annotations
from proofgate.sarif_v2_hardened_exporter import normalize_sarif_artifact_uri_v2

import ast
import hashlib
import json
import math
import re
from dataclasses import dataclass, field
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple

GATE_ID = "PROOFGATE-G96"
GATE_VERSION = "1.0.0"
STANDARD_LEAN_AXIOMS: frozenset[str] = frozenset(
    {"propext", "Classical.choice", "Quot.sound"}
)
FORBIDDEN_LEAN_TOKENS: Tuple[str, ...] = (
    "sorry",
    "admit",
    "axiom ",
    "native_decide",
    "implemented_by",
    "unsafe ",
)


# ---------------------------------------------------------------------------
# Input Validation Helpers
# ---------------------------------------------------------------------------

def _is_strict_int(val: Any) -> bool:
    return type(val) is int


def _is_finite_number(val: Any) -> bool:
    if isinstance(val, bool):
        return False
    if not isinstance(val, (int, float)):
        return False
    return math.isfinite(float(val))


# ---------------------------------------------------------------------------
# Ring 1: ProofVMM 5-Tier Maturity Lattice & Cycle-Safe DAG Propagation
# (Mickus & Petkevicius, arXiv:2611.37742v1)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class ProofVmmNode:
    node_id: str
    l_tech: int  # 0..4 automated verification maturity
    l_cred: int  # 0..4 audited semantic faithfulness maturity (must satisfy l_cred <= l_tech)
    dependencies: Tuple[str, ...] = ()
    is_target: bool = False
    fixed_constant_special_case: bool = False
    totalisation_trap: bool = False
    mis_indexed_spec: bool = False
    auxiliary_only_untouched_target: bool = False


@dataclass(frozen=True)
class ProofVmmReport:
    effective_l_tech: Dict[str, int]
    effective_l_cred: Dict[str, int]
    compile_faithfulness_gap: Dict[str, int]
    max_gap: int
    target_gaps: Dict[str, int]
    cycles_detected: Tuple[Tuple[str, ...], ...]
    findings: Tuple[Dict[str, Any], ...]
    passed: bool


def _tarjan_sccs(nodes: Sequence[str], adj: Mapping[str, Sequence[str]]) -> List[List[str]]:
    index_counter = 0
    stack: List[str] = []
    on_stack: Set[str] = set()
    index: Dict[str, int] = {}
    lowlink: Dict[str, int] = {}
    sccs: List[List[str]] = []

    def strongconnect(v: str) -> None:
        nonlocal index_counter
        index[v] = index_counter
        lowlink[v] = index_counter
        index_counter += 1
        stack.append(v)
        on_stack.add(v)
        for w in adj.get(v, ()):
            if w not in index:
                strongconnect(w)
                lowlink[v] = min(lowlink[v], lowlink[w])
            elif w in on_stack:
                lowlink[v] = min(lowlink[v], index[w])
        if lowlink[v] == index[v]:
            comp: List[str] = []
            while True:
                w = stack.pop()
                on_stack.remove(w)
                comp.append(w)
                if w == v:
                    break
            sccs.append(sorted(comp))

    for v in sorted(nodes):
        if v not in index:
            strongconnect(v)
    return sccs


def audit_proofvmm_dag(
    nodes: Sequence[ProofVmmNode],
    max_allowed_gap: int = 0,
) -> ProofVmmReport:
    """Evaluate ProofVMM L_tech, L_cred, and Compile-Faithfulness Gap Delta = L_tech - L_cred
    with cycle-safe monotone weakest-link propagation across the dependency graph.
    """
    if not _is_strict_int(max_allowed_gap) or max_allowed_gap < 0 or max_allowed_gap > 4:
        raise ValueError("max_allowed_gap must be an int in [0, 4]")
    if not nodes:
        raise ValueError("nodes must be non-empty")

    node_map: Dict[str, ProofVmmNode] = {}
    findings: List[Dict[str, Any]] = []
    for nd in nodes:
        if nd.node_id in node_map:
            raise ValueError(f"duplicate node_id: {nd.node_id}")
        if not (_is_strict_int(nd.l_tech) and 0 <= nd.l_tech <= 4):
            raise ValueError(f"l_tech out of [0,4] for {nd.node_id}")
        if not (_is_strict_int(nd.l_cred) and 0 <= nd.l_cred <= 4):
            raise ValueError(f"l_cred out of [0,4] for {nd.node_id}")
        node_map[nd.node_id] = nd

    adj: Dict[str, List[str]] = {}
    for nid, nd in node_map.items():
        valid_deps: List[str] = []
        for dep in nd.dependencies:
            if dep not in node_map:
                findings.append(
                    {
                        "rule_id": "PG96-R1-MISSING-DEP",
                        "level": "error",
                        "node_id": nid,
                        "message": f"Node '{nid}' references missing dependency '{dep}'.",
                    }
                )
            else:
                valid_deps.append(dep)
        adj[nid] = sorted(set(valid_deps))

    sccs = _tarjan_sccs(list(node_map.keys()), adj)
    cycles: List[Tuple[str, ...]] = []
    cyclic_nodes: Set[str] = set()
    for comp in sccs:
        if len(comp) > 1 or (len(comp) == 1 and comp[0] in adj[comp[0]]):
            cycles.append(tuple(comp))
            cyclic_nodes.update(comp)
            findings.append(
                {
                    "rule_id": "PG96-R1-DEP-CYCLE",
                    "level": "error",
                    "node_id": comp[0],
                    "message": f"Dependency cycle detected across SCC {comp}; maturity clamped to L0.",
                }
            )

    # Local caps based on ProofVMM semantic-faithfulness traps
    local_tech: Dict[str, int] = {}
    local_cred: Dict[str, int] = {}
    for nid, nd in node_map.items():
        lt = nd.l_tech
        lc = min(nd.l_cred, lt)
        if nd.l_cred > nd.l_tech:
            findings.append(
                {
                    "rule_id": "PG96-R1-CRED-EXCEEDS-TECH",
                    "level": "error",
                    "node_id": nid,
                    "message": f"Node '{nid}' has l_cred={nd.l_cred} > l_tech={nd.l_tech}; clamped to {lt}.",
                }
            )
        if nd.fixed_constant_special_case:
            lc = min(lc, 1)
            findings.append(
                {
                    "rule_id": "PG96-R1-FIXED-CONST-SPECIAL-CASE",
                    "level": "error",
                    "node_id": nid,
                    "message": f"Node '{nid}' proves a fixed-constant special case; L_cred capped at L1.",
                }
            )
        if nd.totalisation_trap:
            lc = min(lc, 1)
            findings.append(
                {
                    "rule_id": "PG96-R1-TOTALISATION-TRAP",
                    "level": "error",
                    "node_id": nid,
                    "message": f"Node '{nid}' contains a Lean totalisation trap (e.g., Nat subtraction/div-by-zero); L_cred capped at L1.",
                }
            )
        if nd.mis_indexed_spec:
            lc = min(lc, 1)
            findings.append(
                {
                    "rule_id": "PG96-R1-MISINDEXED-SPEC",
                    "level": "error",
                    "node_id": nid,
                    "message": f"Node '{nid}' has a mis-indexed specification; L_cred capped at L1.",
                }
            )
        if nd.auxiliary_only_untouched_target:
            lc = min(lc, 0)
            findings.append(
                {
                    "rule_id": "PG96-R1-AUXILIARY-UNTOUCHED-TARGET",
                    "level": "error",
                    "node_id": nid,
                    "message": f"Node '{nid}' only proves auxiliary lemmas leaving target leaf untouched; L_cred capped at L0.",
                }
            )
        if nid in cyclic_nodes:
            lt = 0
            lc = 0
        local_tech[nid] = lt
        local_cred[nid] = lc

    # Monotone fixed-point weakest-link propagation (terminates in <= |V| rounds)
    eff_tech = dict(local_tech)
    eff_cred = dict(local_cred)
    for _ in range(len(node_map)):
        changed = False
        for nid, deps in adj.items():
            for dep in deps:
                if eff_tech[dep] < eff_tech[nid]:
                    eff_tech[nid] = eff_tech[dep]
                    changed = True
                if eff_cred[dep] < eff_cred[nid]:
                    eff_cred[nid] = eff_cred[dep]
                    changed = True
        if not changed:
            break

    gaps: Dict[str, int] = {}
    target_gaps: Dict[str, int] = {}
    for nid in sorted(node_map.keys()):
        eff_cred[nid] = min(eff_cred[nid], eff_tech[nid])
        gap = eff_tech[nid] - eff_cred[nid]
        gaps[nid] = gap
        if node_map[nid].is_target:
            target_gaps[nid] = gap
        if gap > max_allowed_gap:
            findings.append(
                {
                    "rule_id": "PG96-R1-COMPILE-FAITHFULNESS-GAP",
                    "level": "error",
                    "node_id": nid,
                    "message": (
                        f"Node '{nid}' has Compile-Faithfulness Gap Delta={gap} "
                        f"(L_tech={eff_tech[nid]}, L_cred={eff_cred[nid]}, limit={max_allowed_gap})."
                    ),
                }
            )

    max_gap = max(gaps.values()) if gaps else 0
    has_errors = any(f["level"] == "error" for f in findings)
    return ProofVmmReport(
        effective_l_tech=eff_tech,
        effective_l_cred=eff_cred,
        compile_faithfulness_gap=gaps,
        max_gap=max_gap,
        target_gaps=target_gaps,
        cycles_detected=tuple(cycles),
        findings=tuple(findings),
        passed=not has_errors,
    )


# ---------------------------------------------------------------------------
# Ring 2: Transitive Recursor-Elimination & Trivially-True Predicate Audit
# (Schiller, arXiv:2611.37492v1)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class LeanDependencyCertificate:
    theorem_name: str
    axioms_used: Tuple[str, ...]
    reachable_constants: Tuple[str, ...]
    certificate_types: Tuple[str, ...]
    trivial_true_predicates: Tuple[str, ...] = ()
    primitive_projections_only: bool = False
    source_snippet: str = ""


@dataclass(frozen=True)
class RecursorAuditReport:
    theorem_name: str
    kernel_valid: bool
    recursor_eliminated_types: Tuple[str, ...]
    transport_only_types: Tuple[str, ...]
    trivial_predicates_reached: Tuple[str, ...]
    inferred_l_tech: int
    inferred_l_cred: int
    inferred_gap: int
    findings: Tuple[Dict[str, Any], ...]
    passed: bool


def audit_recursor_elimination(
    cert: LeanDependencyCertificate,
) -> RecursorAuditReport:
    """Separate kernel validity (L_tech) from semantic certificate elimination (L_cred).
    If a certificate type is reachable/transported without reaching its recursors
    (.rec / .casesOn / .recOn), or relies on a trivially-True predicate along the
    dependency route, report PG96-R2-TRANSPORT-ONLY and widen Delta = L_tech - L_cred.
    """
    findings: List[Dict[str, Any]] = []
    axioms_set = set(cert.axioms_used)
    non_std_axioms = sorted(axioms_set - STANDARD_LEAN_AXIOMS)
    lower_src = cert.source_snippet

    forbidden_hits = [
        tok.strip() for tok in FORBIDDEN_LEAN_TOKENS if tok in lower_src
    ]
    if non_std_axioms:
        findings.append(
            {
                "rule_id": "PG96-R2-NONSTANDARD-AXIOM",
                "level": "error",
                "node_id": cert.theorem_name,
                "message": f"Non-standard axioms detected: {non_std_axioms}.",
            }
        )
    if forbidden_hits:
        findings.append(
            {
                "rule_id": "PG96-R2-FORBIDDEN-TOKEN",
                "level": "error",
                "node_id": cert.theorem_name,
                "message": f"Forbidden Lean escape tokens in source: {forbidden_hits}.",
            }
        )

    kernel_valid = (len(non_std_axioms) == 0) and (len(forbidden_hits) == 0)
    reachable = set(cert.reachable_constants)

    eliminated: List[str] = []
    transport_only: List[str] = []
    for ctype in sorted(set(cert.certificate_types)):
        rec_names = {f"{ctype}.rec", f"{ctype}.recOn", f"{ctype}.casesOn"}
        if reachable & rec_names:
            eliminated.append(ctype)
        else:
            transport_only.append(ctype)
            findings.append(
                {
                    "rule_id": "PG96-R2-TRANSPORT-ONLY",
                    "level": "warning" if kernel_valid else "error",
                    "node_id": cert.theorem_name,
                    "message": (
                        f"Certificate type '{ctype}' is transported without recursor "
                        f"elimination (.rec/.recOn/.casesOn not in transitive closure)."
                    ),
                }
            )

    triv_reached = sorted(set(cert.trivial_true_predicates) & reachable)
    if triv_reached:
        findings.append(
            {
                "rule_id": "PG96-R2-TRIVIAL-TRUE-PREDICATE",
                "level": "warning" if kernel_valid else "error",
                "node_id": cert.theorem_name,
                "message": (
                    f"Trivially-True predicate(s) {triv_reached} reached on dependency route; "
                    f"valid in kernel but reduces semantic faithfulness L_cred."
                ),
            }
        )

    if cert.primitive_projections_only and cert.certificate_types:
        findings.append(
            {
                "rule_id": "PG96-R2-PRIM-PROJ-ONLY",
                "level": "warning" if kernel_valid else "error",
                "node_id": cert.theorem_name,
                "message": "Only primitive projections detected; no explicit eliminator reached.",
            }
        )

    inferred_l_tech = 3 if kernel_valid else 0
    if not kernel_valid:
        inferred_l_cred = 0
    elif transport_only or triv_reached or cert.primitive_projections_only:
        inferred_l_cred = 1
    else:
        inferred_l_cred = 3

    gap = inferred_l_tech - inferred_l_cred
    passed = kernel_valid and gap == 0
    return RecursorAuditReport(
        theorem_name=cert.theorem_name,
        kernel_valid=kernel_valid,
        recursor_eliminated_types=tuple(eliminated),
        transport_only_types=tuple(transport_only),
        trivial_predicates_reached=tuple(triv_reached),
        inferred_l_tech=inferred_l_tech,
        inferred_l_cred=inferred_l_cred,
        inferred_gap=gap,
        findings=tuple(findings),
        passed=passed,
    )


# ---------------------------------------------------------------------------
# Ring 3: Exact Bures-Wasserstein Spectral/Organizational Decomposition
# + Vendi Score Diversity (Yi & Wang arXiv:2611.36791v1; Friedman & Dieng 2022)
# ---------------------------------------------------------------------------

def _validate_symmetric_matrix(mat: Sequence[Sequence[float]], name: str) -> List[List[float]]:
    n = len(mat)
    if n == 0:
        raise ValueError(f"{name} must be non-empty")
    out: List[List[float]] = []
    for i, row in enumerate(mat):
        if len(row) != n:
            raise ValueError(f"{name} must be square ({n}x{n})")
        out_row: List[float] = []
        for j, val in enumerate(row):
            if not _is_finite_number(val):
                raise ValueError(f"{name}[{i}][{j}] is not a finite number")
            out_row.append(float(val))
        out.append(out_row)
    for i in range(n):
        for j in range(i + 1, n):
            if abs(out[i][j] - out[j][i]) > 1e-7:
                raise ValueError(f"{name} is not symmetric at ({i},{j})")
            avg = 0.5 * (out[i][j] + out[j][i])
            out[i][j] = avg
            out[j][i] = avg
    return out


def _jacobi_eigh(mat: List[List[float]], max_iter: int = 200) -> Tuple[List[float], List[List[float]]]:
    """Deterministic Jacobi eigendecomposition for real symmetric matrices.
    Returns (eigenvalues_desc, eigenvectors_columns) where A = U diag(evals) U^T.
    """
    n = len(mat)
    a = [row[:] for row in mat]
    v = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]

    for _ in range(max_iter * max(1, n * n)):
        p, q = 0, 1
        max_off = 0.0
        for i in range(n):
            for j in range(i + 1, n):
                val = abs(a[i][j])
                if val > max_off:
                    max_off = val
                    p, q = i, j
        if max_off < 1e-14:
            break
        app = a[p][p]
        aqq = a[q][q]
        apq = a[p][q]
        tau = (aqq - app) / (2.0 * apq)
        t = math.copysign(1.0 / (abs(tau) + math.hypot(1.0, tau)), tau) if tau != 0.0 else 1.0
        c = 1.0 / math.hypot(1.0, t)
        s = t * c

        a[p][p] = app - t * apq
        a[q][q] = aqq + t * apq
        a[p][q] = 0.0
        a[q][p] = 0.0
        for r in range(n):
            if r != p and r != q:
                arp = a[r][p]
                arq = a[r][q]
                a[r][p] = c * arp - s * arq
                a[p][r] = a[r][p]
                a[r][q] = s * arp + c * arq
                a[q][r] = a[r][q]
        for r in range(n):
            vrp = v[r][p]
            vrq = v[r][q]
            v[r][p] = c * vrp - s * vrq
            v[r][q] = s * vrp + c * vrq

    evals = [a[i][i] for i in range(n)]
    order = sorted(range(n), key=lambda k: evals[k], reverse=True)
    evals_sorted = [evals[k] for k in order]
    u_sorted = [[v[r][k] for k in order] for r in range(n)]
    return evals_sorted, u_sorted


def _matmul(a: List[List[float]], b: List[List[float]]) -> List[List[float]]:
    n = len(a)
    m = len(b[0])
    p = len(b)
    out = [[0.0] * m for _ in range(n)]
    for i in range(n):
        ai = a[i]
        oi = out[i]
        for k in range(p):
            aik = ai[k]
            if aik != 0.0:
                bk = b[k]
                for j in range(m):
                    oi[j] += aik * bk[j]
    return out


def _transpose(a: List[List[float]]) -> List[List[float]]:
    if not a:
        return []
    return [[a[r][c] for r in range(len(a))] for c in range(len(a[0]))]


def _normalize_trace_one_psd(mat: Sequence[Sequence[float]], name: str) -> List[List[float]]:
    m = _validate_symmetric_matrix(mat, name)
    evals, _ = _jacobi_eigh(m)
    if min(evals) < -1e-7:
        raise ValueError(f"{name} is not PSD (min_eig={min(evals):.3e})")
    tr = sum(m[i][i] for i in range(len(m)))
    if tr <= 1e-12:
        raise ValueError(f"{name} trace must be positive")
    return [[val / tr for val in row] for row in m]


def vendi_score_order1(kernel_matrix: Sequence[Sequence[float]]) -> float:
    """Compute Vendi Score VS_1 = exp(-sum(lam_i * ln(lam_i))) for trace-normalized PSD kernel."""
    rho = _normalize_trace_one_psd(kernel_matrix, "kernel_matrix")
    evals, _ = _jacobi_eigh(rho)
    entropy = 0.0
    for lam in evals:
        if lam > 1e-15:
            entropy -= lam * math.log(lam)
    return math.exp(entropy)


@dataclass(frozen=True)
class BwDecompositionReport:
    bw_sq: float
    spectral_energy: float
    organizational_energy: float
    spectral_share: float
    organizational_share: float
    conservation_error: float
    vendi_ref: float
    vendi_cur: float
    dominant_shift: str  # "NONE", "SPECTRAL_COVERAGE_IMBALANCE", "ORGANIZATIONAL_MODE_SHIFT"
    passed: bool


def decompose_bures_wasserstein_shift(
    ref_operator: Sequence[Sequence[float]],
    cur_operator: Sequence[Sequence[float]],
    min_vendi_cur: float = 2.50,
    max_org_energy: float = 0.35,
) -> BwDecompositionReport:
    """Exact eigenspace-invariant decomposition of d_BW^2(A, B) = E_spec + E_org
    for trace-one PSD operators A (ref) and B (cur) per Yi & Wang (arXiv:2611.36791v1).
    """
    if not _is_finite_number(min_vendi_cur) or float(min_vendi_cur) < 1.0:
        raise ValueError("min_vendi_cur must be a finite number >= 1.0")
    if not _is_finite_number(max_org_energy) or float(max_org_energy) < 0.0:
        raise ValueError("max_org_energy must be a finite number >= 0.0")

    a = _normalize_trace_one_psd(ref_operator, "ref_operator")
    b = _normalize_trace_one_psd(cur_operator, "cur_operator")
    n = len(a)
    if len(b) != n:
        raise ValueError("ref_operator and cur_operator must have the same dimension")

    evals_a, u_a = _jacobi_eigh(a)
    evals_a = [max(0.0, e) for e in evals_a]
    s_a = sum(evals_a)
    evals_a = [e / s_a for e in evals_a]

    # A^(1/2) = U diag(sqrt(evals_a)) U^T
    u_sqrt = [[u_a[r][c] * math.sqrt(evals_a[c]) for c in range(n)] for r in range(n)]
    a_half = _matmul(u_sqrt, _transpose(u_a))
    m = _matmul(_matmul(a_half, b), a_half)
    # Symmetrize numerical rounding
    for i in range(n):
        for j in range(i + 1, n):
            avg = 0.5 * (m[i][j] + m[j][i])
            m[i][j] = avg
            m[j][i] = avg

    evals_m, _ = _jacobi_eigh(m)
    fidelity_full = sum(math.sqrt(max(0.0, e)) for e in evals_m)
    bw_sq = max(0.0, 2.0 - 2.0 * fidelity_full)

    # Basis-invariant pinching of B onto eigenspaces of A (handles degenerate eigenvalues)
    b_in_a = _matmul(_matmul(_transpose(u_a), b), u_a)
    groups: List[List[int]] = []
    for idx in range(n):
        if not groups or abs(evals_a[idx] - evals_a[groups[-1][0]]) > 1e-8:
            groups.append([idx])
        else:
            groups[-1].append(idx)

    fidelity_pinched = 0.0
    for grp in groups:
        lam = evals_a[grp[0]]
        if len(grp) == 1:
            bi = max(0.0, b_in_a[grp[0]][grp[0]])
            fidelity_pinched += math.sqrt(lam * bi)
        else:
            sub = [[b_in_a[i][j] for j in grp] for i in grp]
            sub_evals, _ = _jacobi_eigh(sub)
            fidelity_pinched += math.sqrt(lam) * sum(math.sqrt(max(0.0, e)) for e in sub_evals)

    e_spec = max(0.0, 2.0 - 2.0 * fidelity_pinched)
    e_org = max(0.0, bw_sq - e_spec)
    conservation_err = abs((e_spec + e_org) - bw_sq)

    if bw_sq <= 1e-12:
        spec_share = 0.0
        org_share = 0.0
        dominant = "NONE"
    else:
        spec_share = e_spec / bw_sq
        org_share = e_org / bw_sq
        dominant = (
            "SPECTRAL_COVERAGE_IMBALANCE"
            if e_spec >= e_org
            else "ORGANIZATIONAL_MODE_SHIFT"
        )

    v_ref = vendi_score_order1(a)
    v_cur = vendi_score_order1(b)
    passed = (v_cur >= float(min_vendi_cur)) and (e_org <= float(max_org_energy))
    return BwDecompositionReport(
        bw_sq=bw_sq,
        spectral_energy=e_spec,
        organizational_energy=e_org,
        spectral_share=spec_share,
        organizational_share=org_share,
        conservation_error=conservation_err,
        vendi_ref=v_ref,
        vendi_cur=v_cur,
        dominant_shift=dominant,
        passed=passed,
    )


# ---------------------------------------------------------------------------
# Ring 4: Pure-AST Feature Kernel Builder & Unified G96 SARIF v2.1.0 Runner
# ---------------------------------------------------------------------------

def extract_python_ast_profile(source: str) -> Dict[str, float]:
    """Extract normalized AST node-type histogram for Vendi / BW diversity auditing."""
    tree = ast.parse(source)
    counts: Dict[str, int] = {}
    for node in ast.walk(tree):
        key = type(node).__name__
        counts[key] = counts.get(key, 0) + 1
    norm = math.sqrt(sum(v * v for v in counts.values())) or 1.0
    return {k: v / norm for k, v in counts.items()}


def build_cosine_kernel(profiles: Sequence[Mapping[str, float]]) -> List[List[float]]:
    """Build PSD cosine-similarity kernel matrix from L2-normalized AST feature dicts."""
    n = len(profiles)
    if n == 0:
        raise ValueError("profiles must be non-empty")
    mat = [[0.0] * n for _ in range(n)]
    for i in range(n):
        mat[i][i] = 1.0
        pi = profiles[i]
        for j in range(i + 1, n):
            pj = profiles[j]
            dot = sum(v * pj.get(k, 0.0) for k, v in pi.items())
            val = max(-1.0, min(1.0, dot))
            mat[i][j] = val
            mat[j][i] = val
    return mat


def export_g96_sarif(
    vmm_report: ProofVmmReport,
    rec_reports: Sequence[RecursorAuditReport],
    bw_report: BwDecompositionReport,
    artifact_uri: str = "formal/ProofGateG96ProofVmmRecursorBwSoundness.lean",
) -> Dict[str, Any]:
    """Emit OASIS SARIF v2.1.0 report with canonical SHA-256 receipt."""
    results: List[Dict[str, Any]] = []
    for f in vmm_report.findings:
        results.append(
            {
                "ruleId": f["rule_id"],
                "level": f["level"],
                "message": {"text": f["message"]},
                "locations": [
                    {"physicalLocation": {"artifactLocation": {"uri": normalize_sarif_artifact_uri_v2(artifact_uri)}}}
                ],
                "properties": {"node_id": f["node_id"]},
            }
        )
    for rr in rec_reports:
        for f in rr.findings:
            results.append(
                {
                    "ruleId": f["rule_id"],
                    "level": f["level"],
                    "message": {"text": f["message"]},
                    "locations": [
                        {"physicalLocation": {"artifactLocation": {"uri": normalize_sarif_artifact_uri_v2(artifact_uri)}}}
                    ],
                    "properties": {
                        "theorem_name": rr.theorem_name,
                        "inferred_gap": rr.inferred_gap,
                    },
                }
            )
    if not bw_report.passed:
        results.append(
            {
                "ruleId": "PG96-R3-BW-VENDI-SHIFT",
                "level": "error",
                "message": {
                    "text": (
                        f"BW-Vendi diversity gate failed: VS_1={bw_report.vendi_cur:.4f}, "
                        f"E_org={bw_report.organizational_energy:.6f}, "
                        f"dominant={bw_report.dominant_shift}."
                    )
                },
                "locations": [
                    {"physicalLocation": {"artifactLocation": {"uri": normalize_sarif_artifact_uri_v2(artifact_uri)}}}
                ],
            }
        )

    canonical_payload = json.dumps(
        {
            "gate_id": GATE_ID,
            "version": GATE_VERSION,
            "vmm_passed": vmm_report.passed,
            "max_gap": vmm_report.max_gap,
            "rec_passed": all(r.passed for r in rec_reports),
            "bw_passed": bw_report.passed,
            "bw_sq": round(bw_report.bw_sq, 10),
            "e_spec": round(bw_report.spectral_energy, 10),
            "e_org": round(bw_report.organizational_energy, 10),
            "vendi_cur": round(bw_report.vendi_cur, 10),
            "result_count": len(results),
        },
        sort_keys=True,
        separators=(",", ":"),
    )
    receipt_sha256 = hashlib.sha256(canonical_payload.encode("utf-8")).hexdigest()

    return {
        "version": "2.1.0",
        "schema": "https://json.schemastore.org/sarif-2.1.0.json",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": GATE_ID,
                        "version": GATE_VERSION,
                        "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                    }
                },
                "results": results,
                "properties": {
                    "receipt_sha256": receipt_sha256,
                    "overall_passed": (
                        vmm_report.passed
                        and all(r.passed for r in rec_reports)
                        and bw_report.passed
                    ),
                    "bw_sq": bw_report.bw_sq,
                    "spectral_energy": bw_report.spectral_energy,
                    "organizational_energy": bw_report.organizational_energy,
                    "vendi_cur": bw_report.vendi_cur,
                },
            }
        ],
    }


def run_self_benchmark() -> Dict[str, Any]:
    """Run built-in benchmark demonstrating ProofVMM gap, recursor transport audit,
    and BW spectral vs organizational decomposition with VS_1 >= 3.0.
    """
    # 1) Clean vs Gapped ProofVMM DAG
    clean_nodes = [
        ProofVmmNode("lemma_base", l_tech=4, l_cred=4),
        ProofVmmNode("thm_main", l_tech=4, l_cred=4, dependencies=("lemma_base",), is_target=True),
    ]
    gapped_nodes = [
        ProofVmmNode("aux_special", l_tech=3, l_cred=3, fixed_constant_special_case=True),
        ProofVmmNode("thm_target", l_tech=3, l_cred=3, dependencies=("aux_special",), is_target=True),
    ]
    vmm_clean = audit_proofvmm_dag(clean_nodes)
    vmm_gapped = audit_proofvmm_dag(gapped_nodes)

    # 2) Schiller Recursor-Elimination Audit
    rec_valid = audit_recursor_elimination(
        LeanDependencyCertificate(
            theorem_name="main_certified",
            axioms_used=("propext", "Classical.choice", "Quot.sound"),
            reachable_constants=("GeoCert.rec", "GeoCert.mk", "geoOf"),
            certificate_types=("GeoCert",),
            trivial_true_predicates=("anyGeometry",),
        )
    )
    rec_transport = audit_recursor_elimination(
        LeanDependencyCertificate(
            theorem_name="transport_only_claim",
            axioms_used=("propext", "Classical.choice", "Quot.sound"),
            reachable_constants=("GeoCert.mk", "anyGeometry"),
            certificate_types=("GeoCert",),
            trivial_true_predicates=("anyGeometry",),
            primitive_projections_only=True,
        )
    )

    # 3) BW Spectral vs Organizational Decomposition on 4 orthogonal AST families (VS_1 = 4.0)
    ref_op = [
        [0.25, 0.0, 0.0, 0.0],
        [0.0, 0.25, 0.0, 0.0],
        [0.0, 0.0, 0.25, 0.0],
        [0.0, 0.0, 0.0, 0.25],
    ]
    # Coverage imbalance (commuting with diagonal non-degenerate ref)
    ref_nondeg = [
        [0.40, 0.0, 0.0, 0.0],
        [0.0, 0.30, 0.0, 0.0],
        [0.0, 0.0, 0.20, 0.0],
        [0.0, 0.0, 0.0, 0.10],
    ]
    cur_imbalance = [
        [0.55, 0.0, 0.0, 0.0],
        [0.0, 0.20, 0.0, 0.0],
        [0.0, 0.0, 0.15, 0.0],
        [0.0, 0.0, 0.0, 0.10],
    ]
    # Mode-merging / rotated eigenbasis (same eigenvalues as ref_nondeg, rotated 45 deg in (0,1))
    c = math.cos(math.pi / 4.0)
    s = math.sin(math.pi / 4.0)
    r00 = 0.40 * c * c + 0.30 * s * s
    r11 = 0.40 * s * s + 0.30 * c * c
    r01 = (0.40 - 0.30) * c * s
    cur_rotated = [
        [r00, r01, 0.0, 0.0],
        [r01, r11, 0.0, 0.0],
        [0.0, 0.0, 0.20, 0.0],
        [0.0, 0.0, 0.0, 0.10],
    ]
    bw_uniform = decompose_bures_wasserstein_shift(ref_op, ref_op, min_vendi_cur=3.0)
    bw_imbalance = decompose_bures_wasserstein_shift(ref_nondeg, cur_imbalance, min_vendi_cur=3.0)
    bw_rotated = decompose_bures_wasserstein_shift(ref_nondeg, cur_rotated, min_vendi_cur=3.0)
    sarif = export_g96_sarif(vmm_clean, [rec_valid], bw_uniform)
    return {
        "gate_id": GATE_ID,
        "version": GATE_VERSION,
        "vmm_clean_passed": vmm_clean.passed,
        "vmm_gapped_max_gap": vmm_gapped.max_gap,
        "rec_valid_passed": rec_valid.passed,
        "rec_transport_kernel_valid": rec_transport.kernel_valid,
        "rec_transport_gap": rec_transport.inferred_gap,
        "bw_uniform_vendi": round(bw_uniform.vendi_cur, 6),
        "bw_imbalance": {
            "bw_sq": round(bw_imbalance.bw_sq, 8),
            "e_spec": round(bw_imbalance.spectral_energy, 8),
            "e_org": round(bw_imbalance.organizational_energy, 8),
            "dominant": bw_imbalance.dominant_shift,
            "vendi_cur": round(bw_imbalance.vendi_cur, 6),
        },
        "bw_rotated": {
            "bw_sq": round(bw_rotated.bw_sq, 8),
            "e_spec": round(bw_rotated.spectral_energy, 8),
            "e_org": round(bw_rotated.organizational_energy, 8),
            "dominant": bw_rotated.dominant_shift,
            "vendi_cur": round(bw_rotated.vendi_cur, 6),
        },
        "sarif_receipt_sha256": sarif["runs"][0]["properties"]["receipt_sha256"],
        "overall_clean_passed": sarif["runs"][0]["properties"]["overall_passed"],
    }


if __name__ == "__main__":
    print(json.dumps(run_self_benchmark(), indent=2, sort_keys=True))
