# SPDX-License-Identifier: MIT
"""ProofGate G96 v1.1.0: ProofVMM Compile-Faithfulness Gap, Recursor-Elimination Transport Audit,
Bures-Wasserstein Spectral/Organizational Diversity Decomposition, OASIS SARIF v2.1.0, and RFC 6962 Receipt.

Grounded in primary arXiv literature:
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
from dataclasses import dataclass
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple

from .muhur_rfc6962 import MerkleTree, canonical_json_bytes

GATE_ID = "PROOFGATE-G96"
GATE_VERSION = "1.1.0"
STANDARD_LEAN_AXIOMS: frozenset[str] = frozenset(
    {"propext", "Classical.choice", "Quot.sound"}
)
FORBIDDEN_LEAN_TOKENS: Tuple[str, ...] = (
    "sorry",
    "admit",
    "axiom",
    "native_decide",
    "implemented_by",
    "unsafe",
)
_FORBIDDEN_LEAN_RE = re.compile(
    r"\b(?:sorry|admit|axiom|native_decide|implemented_by|unsafe)\b"
)
_THEOREM_DECL_RE = re.compile(
    r"^\s*(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*"
    r"(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_.']*)",
    re.MULTILINE,
)
_AUTO_IMPLICIT_FALSE_RE = re.compile(
    r"\bset_option\s+autoImplicit\s+false\b"
)
_TRIVIAL_DECL_RE = re.compile(
    r":\s*True\s*:=\s*(?:by\s+)?trivial\b"
)

G96_SARIF_RULES: Tuple[Dict[str, Any], ...] = (
    {"id": "PG96-R1-MISSING-DEP", "shortDescription": {"text": "ProofVMM node references missing dependency."}},
    {"id": "PG96-R1-DEP-CYCLE", "shortDescription": {"text": "Dependency cycle detected; maturity clamped to L0."}},
    {"id": "PG96-R1-CRED-EXCEEDS-TECH", "shortDescription": {"text": "ProofVMM L_cred exceeds L_tech."}},
    {"id": "PG96-R1-FIXED-CONST-SPECIAL-CASE", "shortDescription": {"text": "Fixed-constant special case caps L_cred at L1."}},
    {"id": "PG96-R1-TOTALISATION-TRAP", "shortDescription": {"text": "Lean totalisation trap caps L_cred at L1."}},
    {"id": "PG96-R1-MISINDEXED-SPEC", "shortDescription": {"text": "Mis-indexed specification caps L_cred at L1."}},
    {"id": "PG96-R1-AUXILIARY-UNTOUCHED-TARGET", "shortDescription": {"text": "Auxiliary-only proof leaves target untouched; L_cred capped at L0."}},
    {"id": "PG96-R1-COMPILE-FAITHFULNESS-GAP", "shortDescription": {"text": "Compile-Faithfulness Gap Delta = L_tech - L_cred exceeds threshold."}},
    {"id": "PG96-R2-NONSTANDARD-AXIOM", "shortDescription": {"text": "Non-standard Lean 4 axiom detected."}},
    {"id": "PG96-R2-FORBIDDEN-TOKEN", "shortDescription": {"text": "Forbidden Lean escape token detected in active code."}},
    {"id": "PG96-R2-TRANSPORT-ONLY", "shortDescription": {"text": "Certificate type transported without recursor elimination."}},
    {"id": "PG96-R2-TRIVIAL-TRUE-PREDICATE", "shortDescription": {"text": "Trivially-True predicate reached on dependency route."}},
    {"id": "PG96-R2-PRIM-PROJ-ONLY", "shortDescription": {"text": "Only primitive projections detected without explicit eliminator."}},
    {"id": "PG96-R2-MISSING-AUTO-IMPLICIT-FALSE", "shortDescription": {"text": "Lean file missing set_option autoImplicit false."}},
    {"id": "PG96-R3-BW-VENDI-SHIFT", "shortDescription": {"text": "Bures-Wasserstein organizational shift or Vendi diversity floor violated."}},
)
_RULE_INDEX_BY_ID: Dict[str, int] = {
    rule["id"]: idx for idx, rule in enumerate(G96_SARIF_RULES)
}


# ---------------------------------------------------------------------------
# Input Validation & Lean Lexical Stripping Helpers
# ---------------------------------------------------------------------------

def _is_strict_int(val: Any) -> bool:
    return type(val) is int


def _is_finite_number(val: Any) -> bool:
    if isinstance(val, bool):
        return False
    if not isinstance(val, (int, float)):
        return False
    return math.isfinite(float(val))


def strip_lean_comments_and_strings(source: str) -> str:
    """Strip Lean 4 line comments (--), nested block comments (/- ... -/), and string/char
    literals while preserving line breaks so forbidden-token matching has zero comment/string FPs.
    """
    out: List[str] = []
    n = len(source)
    i = 0
    block_depth = 0
    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue
        if ch == "-" and nxt == "-":
            while i < n and source[i] != "\n":
                out.append(" ")
                i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue
        if ch == '"':
            out.append(" ")
            i += 1
            while i < n:
                c2 = source[i]
                if c2 == "\\" and i + 1 < n:
                    out.append("  ")
                    i += 2
                    continue
                if c2 == '"':
                    out.append(" ")
                    i += 1
                    break
                out.append("\n" if c2 == "\n" else " ")
                i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def find_forbidden_lean_tokens(source: str) -> List[str]:
    """Find forbidden Lean 4 escape tokens in active (comment/string-stripped) code."""
    cleaned = strip_lean_comments_and_strings(source)
    hits = sorted(set(_FORBIDDEN_LEAN_RE.findall(cleaned)))
    return hits


# ---------------------------------------------------------------------------
# Ring 1: ProofVMM 5-Tier Maturity Lattice & Cycle-Safe DAG Propagation
# (Mickus & Petkevicius, arXiv:2611.37742v1)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class ProofVmmNode:
    node_id: str
    l_tech: int  # 0..4 automated verification maturity
    l_cred: int  # 0..4 audited semantic faithfulness maturity (l_cred <= l_tech)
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
    Uses comment/string-stripped word-boundary token scanning (v1.1.0 hardening).
    """
    findings: List[Dict[str, Any]] = []
    axioms_set = set(cert.axioms_used)
    non_std_axioms = sorted(axioms_set - STANDARD_LEAN_AXIOMS)
    forbidden_hits = find_forbidden_lean_tokens(cert.source_snippet)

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
                "message": f"Forbidden Lean escape tokens in active source: {forbidden_hits}.",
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
    dominant_shift: str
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

    u_sqrt = [[u_a[r][c] * math.sqrt(evals_a[c]) for c in range(n)] for r in range(n)]
    a_half = _matmul(u_sqrt, _transpose(u_a))
    m = _matmul(_matmul(a_half, b), a_half)
    for i in range(n):
        for j in range(i + 1, n):
            avg = 0.5 * (m[i][j] + m[j][i])
            m[i][j] = avg
            m[j][i] = avg

    evals_m, _ = _jacobi_eigh(m)
    fidelity_full = sum(math.sqrt(max(0.0, e)) for e in evals_m)
    bw_sq = max(0.0, 2.0 - 2.0 * fidelity_full)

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
# Ring 4: Pure-AST Feature Kernel Builder, RFC 6962 Receipt & OASIS SARIF v2.1.0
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


def _sanitize_sarif_uri(uri: str) -> str:
    clean = (uri or "formal/ProofGateG96ProofVmmRecursorBwSoundness.lean").replace("\\", "/").lstrip("/")
    clean = clean.replace(chr(36), "USD_")
    return clean or "formal/ProofGateG96ProofVmmRecursorBwSoundness.lean"


def build_g96_rfc6962_receipt(
    vmm_report: ProofVmmReport,
    rec_reports: Sequence[RecursorAuditReport],
    bw_report: BwDecompositionReport,
) -> Dict[str, Any]:
    """Build an RFC 6962 SHA-256 Merkle receipt over the 4 G96 verification rings."""
    overall_passed = (
        vmm_report.passed
        and all(r.passed for r in rec_reports)
        and bw_report.passed
    )
    leaf_records: List[Dict[str, Any]] = [
        {
            "ring": "R1_PROOFVMM",
            "passed": vmm_report.passed,
            "max_gap": vmm_report.max_gap,
            "target_gaps": dict(sorted(vmm_report.target_gaps.items())),
            "cycles": [list(c) for c in vmm_report.cycles_detected],
        },
        {
            "ring": "R2_RECURSOR",
            "passed": all(r.passed for r in rec_reports),
            "theorems": [
                {
                    "name": r.theorem_name,
                    "kernel_valid": r.kernel_valid,
                    "inferred_gap": r.inferred_gap,
                    "transport_only": list(r.transport_only_types),
                }
                for r in rec_reports
            ],
        },
        {
            "ring": "R3_BW_VENDI",
            "passed": bw_report.passed,
            "bw_sq": round(bw_report.bw_sq, 10),
            "e_spec": round(bw_report.spectral_energy, 10),
            "e_org": round(bw_report.organizational_energy, 10),
            "vendi_cur": round(bw_report.vendi_cur, 10),
            "dominant_shift": bw_report.dominant_shift,
        },
        {
            "ring": "R4_SUMMARY",
            "gate_id": GATE_ID,
            "version": GATE_VERSION,
            "overall_passed": overall_passed,
        },
    ]
    mt = MerkleTree.from_json_records(leaf_records)
    leaf_hashes = [
        hashlib.sha256(b"\x00" + canonical_json_bytes(rec)).hexdigest()
        for rec in leaf_records
    ]
    inclusion_proofs = [mt.inclusion_proof(i) for i in range(len(leaf_records))]
    return {
        "protocol": "RFC-6962-SHA256",
        "canonicalization": "RFC-8785-JCS",
        "tree_size": mt.size,
        "merkle_root": mt.root_hex,
        "leaf_hashes": leaf_hashes,
        "inclusion_proofs": inclusion_proofs,
        "leaf_records": leaf_records,
    }


def export_g96_sarif(
    vmm_report: ProofVmmReport,
    rec_reports: Sequence[RecursorAuditReport],
    bw_report: BwDecompositionReport,
    artifact_uri: str = "formal/ProofGateG96ProofVmmRecursorBwSoundness.lean",
) -> Dict[str, Any]:
    """Emit OASIS SARIF v2.1.0 report with rules catalog, utf16CodeUnits, SHA-256 receipt,
    and RFC 6962 Merkle inclusion proofs (zero ASCII-36)."""
    safe_uri = _sanitize_sarif_uri(artifact_uri)
    results: List[Dict[str, Any]] = []
    for f in vmm_report.findings:
        rid = str(f["rule_id"])
        results.append(
            {
                "ruleId": rid,
                "ruleIndex": _RULE_INDEX_BY_ID.get(rid, 0),
                "level": f["level"],
                "message": {"text": str(f["message"]).replace(chr(36), "USD_")},
                "locations": [
                    {
                        "physicalLocation": {
                            "artifactLocation": {"uri": normalize_sarif_artifact_uri_v2(safe_uri)},
                            "region": {"startLine": 1, "startColumn": 1},
                        }
                    }
                ],
                "properties": {"node_id": f["node_id"]},
            }
        )
    for rr in rec_reports:
        for f in rr.findings:
            rid = str(f["rule_id"])
            results.append(
                {
                    "ruleId": rid,
                    "ruleIndex": _RULE_INDEX_BY_ID.get(rid, 0),
                    "level": f["level"],
                    "message": {"text": str(f["message"]).replace(chr(36), "USD_")},
                    "locations": [
                        {
                            "physicalLocation": {
                                "artifactLocation": {"uri": normalize_sarif_artifact_uri_v2(safe_uri)},
                                "region": {"startLine": 1, "startColumn": 1},
                            }
                        }
                    ],
                    "properties": {
                        "theorem_name": rr.theorem_name,
                        "inferred_gap": rr.inferred_gap,
                    },
                }
            )
    if not bw_report.passed:
        rid = "PG96-R3-BW-VENDI-SHIFT"
        results.append(
            {
                "ruleId": rid,
                "ruleIndex": _RULE_INDEX_BY_ID.get(rid, 0),
                "level": "error",
                "message": {
                    "text": (
                        f"BW-Vendi diversity gate failed: VS_1={bw_report.vendi_cur:.4f}, "
                        f"E_org={bw_report.organizational_energy:.6f}, "
                        f"dominant={bw_report.dominant_shift}."
                    )
                },
                "locations": [
                    {
                        "physicalLocation": {
                            "artifactLocation": {"uri": normalize_sarif_artifact_uri_v2(safe_uri)},
                            "region": {"startLine": 1, "startColumn": 1},
                        }
                    }
                ],
            }
        )

    overall_passed = (
        vmm_report.passed
        and all(r.passed for r in rec_reports)
        and bw_report.passed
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
    rfc6962_receipt = build_g96_rfc6962_receipt(vmm_report, rec_reports, bw_report)

    return {
        "version": "2.1.0",
        "schema": "https://json.schemastore.org/sarif-2.1.0.json",
        "runs": [
            {
                "columnKind": "utf16CodeUnits",
                "tool": {
                    "driver": {
                        "name": GATE_ID,
                        "version": GATE_VERSION,
                        "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                        "rules": list(G96_SARIF_RULES),
                    }
                },
                "results": results,
                "properties": {
                    "receipt_sha256": receipt_sha256,
                    "rfc6962_merkle_root": rfc6962_receipt["merkle_root"],
                    "rfc6962_receipt": rfc6962_receipt,
                    "overall_passed": overall_passed,
                    "bw_sq": bw_report.bw_sq,
                    "spectral_energy": bw_report.spectral_energy,
                    "organizational_energy": bw_report.organizational_energy,
                    "vendi_cur": bw_report.vendi_cur,
                },
            }
        ],
    }


# ---------------------------------------------------------------------------
# CLI Bundle & Live Lean 4 File Auditors (v1.1.0)
# ---------------------------------------------------------------------------

def build_g96_selftest_bundle() -> Dict[str, Any]:
    """Canonical clean 4-ring G96 bundle (ACCEPT, Delta=0, VS_1=4.0, E_org=0.0)."""
    return {
        "artifact_uri": "formal/ProofGateG96LiveRecursorExperiment.lean",
        "vmm_nodes": [
            {"node_id": "lemma_base", "l_tech": 4, "l_cred": 4, "dependencies": []},
            {"node_id": "thm_main", "l_tech": 4, "l_cred": 4, "dependencies": ["lemma_base"], "is_target": True},
        ],
        "recursor_certificates": [
            {
                "theorem_name": "eliminated_cert_claim",
                "axioms_used": ["propext", "Classical.choice", "Quot.sound"],
                "reachable_constants": ["GeoCert.casesOn", "GeoCert.mk"],
                "certificate_types": ["GeoCert"],
                "trivial_true_predicates": ["anyGeometry"],
                "source_snippet": "-- no sorry here\ntheorem eliminated_cert_claim (c : GeoCert) : c.witness > 0 := c.hPos\n",
            }
        ],
        "bw_ref_operator": [
            [0.25, 0.0, 0.0, 0.0],
            [0.0, 0.25, 0.0, 0.0],
            [0.0, 0.0, 0.25, 0.0],
            [0.0, 0.0, 0.0, 0.25],
        ],
        "bw_cur_operator": [
            [0.25, 0.0, 0.0, 0.0],
            [0.0, 0.25, 0.0, 0.0],
            [0.0, 0.0, 0.25, 0.0],
            [0.0, 0.0, 0.0, 0.25],
        ],
    }


def build_g96_adversarial_demo_bundle() -> Dict[str, Any]:
    """Canonical adversarial G96 bundle triggering Ring 1 (special-case Delta=2),
    Ring 2 (transport-only + trivial predicate Delta=2), and Ring 3 (low Vendi collapse)."""
    return {
        "artifact_uri": "formal/g96_adversarial_demo.lean",
        "vmm_nodes": [
            {
                "node_id": "aux_special",
                "l_tech": 3,
                "l_cred": 3,
                "fixed_constant_special_case": True,
            },
            {
                "node_id": "thm_target",
                "l_tech": 3,
                "l_cred": 3,
                "dependencies": ["aux_special"],
                "is_target": True,
            },
        ],
        "recursor_certificates": [
            {
                "theorem_name": "transport_only_claim",
                "axioms_used": ["propext", "Classical.choice", "Quot.sound"],
                "reachable_constants": ["GeoCert.mk", "anyGeometry"],
                "certificate_types": ["GeoCert"],
                "trivial_true_predicates": ["anyGeometry"],
                "primitive_projections_only": True,
            }
        ],
        "bw_ref_operator": [
            [0.40, 0.0, 0.0, 0.0],
            [0.0, 0.30, 0.0, 0.0],
            [0.0, 0.0, 0.20, 0.0],
            [0.0, 0.0, 0.0, 0.10],
        ],
        "bw_cur_operator": [
            [0.97, 0.0, 0.0, 0.0],
            [0.0, 0.01, 0.0, 0.0],
            [0.0, 0.0, 0.01, 0.0],
            [0.0, 0.0, 0.0, 0.01],
        ],
    }


def audit_g96_bundle(
    bundle: Mapping[str, Any],
    *,
    min_vendi_cur: float = 2.50,
    max_org_energy: float = 0.35,
    max_allowed_gap: int = 0,
    artifact_uri: str = "bundle.json",
) -> Dict[str, Any]:
    """Audit a complete G96 JSON bundle across Rings 1-4 and emit unified JSON + SARIF + RFC 6962 receipt."""
    if not isinstance(bundle, Mapping):
        raise ValueError("G96 bundle must be a JSON object")
    raw_nodes = bundle.get("vmm_nodes")
    if not isinstance(raw_nodes, list) or not raw_nodes:
        raise ValueError("G96 bundle requires a non-empty 'vmm_nodes' list")

    nodes: List[ProofVmmNode] = []
    for item in raw_nodes:
        if not isinstance(item, Mapping):
            raise ValueError("Each vmm_nodes entry must be a JSON object")
        nodes.append(
            ProofVmmNode(
                node_id=str(item["node_id"]),
                l_tech=item["l_tech"],
                l_cred=item["l_cred"],
                dependencies=tuple(str(d) for d in item.get("dependencies", ())),
                is_target=bool(item.get("is_target", False)),
                fixed_constant_special_case=bool(item.get("fixed_constant_special_case", False)),
                totalisation_trap=bool(item.get("totalisation_trap", False)),
                mis_indexed_spec=bool(item.get("mis_indexed_spec", False)),
                auxiliary_only_untouched_target=bool(item.get("auxiliary_only_untouched_target", False)),
            )
        )
    vmm_rep = audit_proofvmm_dag(nodes, max_allowed_gap=max_allowed_gap)

    raw_certs = bundle.get("recursor_certificates", [])
    if not isinstance(raw_certs, list):
        raise ValueError("'recursor_certificates' must be a list")
    rec_reps: List[RecursorAuditReport] = []
    for c_item in raw_certs:
        if not isinstance(c_item, Mapping):
            raise ValueError("Each recursor_certificates entry must be a JSON object")
        rec_reps.append(
            audit_recursor_elimination(
                LeanDependencyCertificate(
                    theorem_name=str(c_item["theorem_name"]),
                    axioms_used=tuple(str(a) for a in c_item.get("axioms_used", ())),
                    reachable_constants=tuple(str(r) for r in c_item.get("reachable_constants", ())),
                    certificate_types=tuple(str(t) for t in c_item.get("certificate_types", ())),
                    trivial_true_predicates=tuple(str(p) for p in c_item.get("trivial_true_predicates", ())),
                    primitive_projections_only=bool(c_item.get("primitive_projections_only", False)),
                    source_snippet=str(c_item.get("source_snippet", "")),
                )
            )
        )

    if "bw_ref_operator" in bundle and "bw_cur_operator" in bundle:
        ref_op = bundle["bw_ref_operator"]
        cur_op = bundle["bw_cur_operator"]
    elif "ast_snippets" in bundle and isinstance(bundle["ast_snippets"], list) and bundle["ast_snippets"]:
        profiles = [extract_python_ast_profile(str(s)) for s in bundle["ast_snippets"]]
        cur_op = build_cosine_kernel(profiles)
        n_dim = len(cur_op)
        ref_op = [[1.0 / n_dim if i == j else 0.0 for j in range(n_dim)] for i in range(n_dim)]
    else:
        ref_op = [
            [0.25, 0.0, 0.0, 0.0],
            [0.0, 0.25, 0.0, 0.0],
            [0.0, 0.0, 0.25, 0.0],
            [0.0, 0.0, 0.0, 0.25],
        ]
        cur_op = ref_op

    bw_rep = decompose_bures_wasserstein_shift(
        ref_op,
        cur_op,
        min_vendi_cur=min_vendi_cur,
        max_org_energy=max_org_energy,
    )
    uri = str(bundle.get("artifact_uri") or artifact_uri)
    sarif = export_g96_sarif(vmm_rep, rec_reps, bw_rep, artifact_uri=uri)
    overall_passed = bool(sarif["runs"][0]["properties"]["overall_passed"])
    violations = [r["ruleId"] for r in sarif["runs"][0]["results"]]
    return {
        "gate_id": GATE_ID,
        "version": GATE_VERSION,
        "verdict": "ACCEPT" if overall_passed else "REJECT",
        "primary_code": "G96_PASS" if overall_passed else (violations[0] if violations else "G96_REJECT"),
        "violations": violations,
        "vmm": {
            "passed": vmm_rep.passed,
            "max_gap": vmm_rep.max_gap,
            "effective_l_tech": vmm_rep.effective_l_tech,
            "effective_l_cred": vmm_rep.effective_l_cred,
            "compile_faithfulness_gap": vmm_rep.compile_faithfulness_gap,
            "target_gaps": vmm_rep.target_gaps,
            "cycles_detected": [list(c) for c in vmm_rep.cycles_detected],
        },
        "recursor": [
            {
                "theorem_name": r.theorem_name,
                "kernel_valid": r.kernel_valid,
                "passed": r.passed,
                "inferred_l_tech": r.inferred_l_tech,
                "inferred_l_cred": r.inferred_l_cred,
                "inferred_gap": r.inferred_gap,
                "recursor_eliminated_types": list(r.recursor_eliminated_types),
                "transport_only_types": list(r.transport_only_types),
                "trivial_predicates_reached": list(r.trivial_predicates_reached),
            }
            for r in rec_reps
        ],
        "bw_vendi": {
            "passed": bw_rep.passed,
            "bw_sq": round(bw_rep.bw_sq, 10),
            "spectral_energy": round(bw_rep.spectral_energy, 10),
            "organizational_energy": round(bw_rep.organizational_energy, 10),
            "vendi_ref": round(bw_rep.vendi_ref, 6),
            "vendi_cur": round(bw_rep.vendi_cur, 6),
            "conservation_error": bw_rep.conservation_error,
            "dominant_shift": bw_rep.dominant_shift,
        },
        "rfc6962_merkle_root": sarif["runs"][0]["properties"]["rfc6962_merkle_root"],
        "receipt_sha256": sarif["runs"][0]["properties"]["receipt_sha256"],
        "sarif": sarif,
    }


def audit_g96_lean_source(
    lean_source: str,
    *,
    certificate_types: Sequence[str] = (),
    trivial_predicates: Sequence[str] = (),
    require_auto_implicit_false: bool = True,
    artifact_uri: str = "candidate.lean",
) -> Dict[str, Any]:
    """Static + structural G96 audit directly on a Lean 4 source file.
    Strips comments/strings before token & recursor inspection and emits SARIF + RFC 6962 receipt.
    """
    cleaned = strip_lean_comments_and_strings(lean_source)
    decls = _THEOREM_DECL_RE.findall(cleaned)
    has_auto_implicit_false = bool(_AUTO_IMPLICIT_FALSE_RE.search(cleaned))
    has_trivial_true = bool(_TRIVIAL_DECL_RE.search(cleaned))
    forbidden_hits = find_forbidden_lean_tokens(lean_source)

    reachable: List[str] = []
    for ctype in certificate_types:
        if re.search(rf"\b{re.escape(ctype)}\.(?:rec|recOn|casesOn)\b", cleaned):
            reachable.append(f"{ctype}.casesOn")
        elif re.search(rf"\b(?:cases|match)\b", cleaned) and re.search(rf"\b{re.escape(ctype)}\b", cleaned):
            reachable.append(f"{ctype}.casesOn")
    for tpred in trivial_predicates:
        if re.search(rf"\b{re.escape(tpred)}\b", cleaned):
            reachable.append(tpred)
    if has_trivial_true:
        reachable.append("trivial_True_goal")

    extra_triv = tuple(sorted(set(trivial_predicates) | ({"trivial_True_goal"} if has_trivial_true else set())))
    rec_rep = audit_recursor_elimination(
        LeanDependencyCertificate(
            theorem_name=decls[-1] if decls else "module_root",
            axioms_used=("propext", "Classical.choice", "Quot.sound"),
            reachable_constants=tuple(sorted(set(reachable))),
            certificate_types=tuple(certificate_types),
            trivial_true_predicates=extra_triv,
            source_snippet=lean_source,
        )
    )
    l_tech = 3 if (not forbidden_hits and (has_auto_implicit_false or not require_auto_implicit_false)) else 0
    l_cred = min(l_tech, rec_rep.inferred_l_cred)
    vmm_rep = audit_proofvmm_dag(
        [
            ProofVmmNode(
                node_id=decls[-1] if decls else "module_root",
                l_tech=l_tech,
                l_cred=l_cred,
                is_target=True,
            )
        ],
        max_allowed_gap=0,
    )
    ident4 = [
        [0.25, 0.0, 0.0, 0.0],
        [0.0, 0.25, 0.0, 0.0],
        [0.0, 0.0, 0.25, 0.0],
        [0.0, 0.0, 0.0, 0.25],
    ]
    bw_rep = decompose_bures_wasserstein_shift(ident4, ident4, min_vendi_cur=2.50)
    sarif = export_g96_sarif(vmm_rep, [rec_rep], bw_rep, artifact_uri=artifact_uri)
    if require_auto_implicit_false and not has_auto_implicit_false:
        rid = "PG96-R2-MISSING-AUTO-IMPLICIT-FALSE"
        sarif["runs"][0]["results"].append(
            {
                "ruleId": rid,
                "ruleIndex": _RULE_INDEX_BY_ID.get(rid, 0),
                "level": "error",
                "message": {"text": "Lean 4 file is missing 'set_option autoImplicit false'."},
                "locations": [
                    {
                        "physicalLocation": {
                            "artifactLocation": {"uri": normalize_sarif_artifact_uri_v2(_sanitize_sarif_uri(artifact_uri))},
                            "region": {"startLine": 1, "startColumn": 1},
                        }
                    }
                ],
            }
        )
        sarif["runs"][0]["properties"]["overall_passed"] = False

    overall_passed = bool(sarif["runs"][0]["properties"]["overall_passed"])
    violations = [r["ruleId"] for r in sarif["runs"][0]["results"]]
    return {
        "gate_id": GATE_ID,
        "version": GATE_VERSION,
        "verdict": "ACCEPT" if overall_passed else "REJECT",
        "primary_code": "G96_LEAN_PASS" if overall_passed else (violations[0] if violations else "G96_LEAN_REJECT"),
        "violations": violations,
        "declarations_found": decls,
        "has_auto_implicit_false": has_auto_implicit_false,
        "forbidden_tokens": forbidden_hits,
        "inferred_l_tech": vmm_rep.effective_l_tech,
        "inferred_l_cred": vmm_rep.effective_l_cred,
        "compile_faithfulness_gap": vmm_rep.compile_faithfulness_gap,
        "rfc6962_merkle_root": sarif["runs"][0]["properties"]["rfc6962_merkle_root"],
        "receipt_sha256": sarif["runs"][0]["properties"]["receipt_sha256"],
        "sarif": sarif,
    }


def run_self_benchmark() -> Dict[str, Any]:
    """Run built-in benchmark demonstrating ProofVMM gap, recursor transport audit,
    and BW spectral vs organizational decomposition with VS_1 >= 3.0."""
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

    ref_op = [
        [0.25, 0.0, 0.0, 0.0],
        [0.0, 0.25, 0.0, 0.0],
        [0.0, 0.0, 0.25, 0.0],
        [0.0, 0.0, 0.0, 0.25],
    ]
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
        "rfc6962_merkle_root": sarif["runs"][0]["properties"]["rfc6962_merkle_root"],
        "overall_clean_passed": sarif["runs"][0]["properties"]["overall_passed"],
    }
