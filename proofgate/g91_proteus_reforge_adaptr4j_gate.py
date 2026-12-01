# SPDX-License-Identifier: MIT
"""ProofGate G91: Proteus-OT Binding Graph + REFORGE 6-Stage Evidence + AdaptR4j Guard + Schur-PSD Vendi.

Literature grounding (verified live via arXiv API, 2026-11-29):
  1. Proteus-OT (Rashid, Hira, Rath, 2026-11-24, https://arxiv.org/abs/2611.33227v1):
     Metadata-conditioned, import-level vendor-protocol incompatibility static auditing
     over a version-pinned binding graph with inspectable witnesses.
  2. REFORGE (Hossain et al., 2026-11-25, DATE 2027, https://arxiv.org/abs/2611.33748v1):
     Multi-stage structured verification evidence ledger preventing 3.9x over-reporting
     from single-criterion testbench pass/fail collapse.
  3. AdaptR4j (Barot & Borkhatariya, 2026-11-24, https://arxiv.org/abs/2611.32015v1):
     Denominator-visibility and unit-mismatch guard preventing invisible-rejection
     metric illusions (94% request failure hidden behind clean latency/error metrics).
  4. Vendi Score (Friedman & Dieng, https://arxiv.org/abs/2210.02410) with Schur-PSD
     kernel K = ((1 + C) / 2)^2 (avoiding non-PSD ReLU-clipped cosine).

Zero currency symbols (chr(36) == 0). Pure standard library.
"""
from __future__ import annotations

import ast
import hashlib
import math
from dataclasses import dataclass
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple


# ---------------------------------------------------------------------------
# 1. Proteus-OT: Metadata-Conditioned Import-Level Target-Binding AST Verifier
# ---------------------------------------------------------------------------

DEFAULT_BINDING_GRAPH: Dict[str, Set[str]] = {
    "snap7": {"siemens_s7"},
    "pycomm3": {"allen_bradley_cip", "rockwell_logix"},
    "pylogix": {"allen_bradley_cip", "rockwell_logix"},
    "pymodbus": {"modbus_tcp", "modbus_rtu", "schneider_m340", "generic_modbus"},
    "opcua": {"opcua_server", "siemens_s7", "beckhoff_twincat"},
    "asyncua": {"opcua_server", "siemens_s7", "beckhoff_twincat"},
    "pyads": {"beckhoff_twincat"},
    "mcprotocol": {"mitsubishi_melsec"},
}


@dataclass(frozen=True)
class BindingWitness:
    line: int
    alias: str
    package: str
    call_symbol: str
    declared_target: str
    allowed_targets: Tuple[str, ...]


@dataclass(frozen=True)
class ProteusAuditResult:
    declared_target: str
    imported_packages: Tuple[str, ...]
    reached_packages: Tuple[str, ...]
    mismatches: Tuple[BindingWitness, ...]
    passed: bool
    score: int


def _root_name(node: ast.AST) -> Optional[str]:
    cur = node
    while isinstance(cur, ast.Attribute):
        cur = cur.value
    if isinstance(cur, ast.Name):
        return cur.id
    return None


def _dotted_name(node: ast.AST) -> str:
    parts: List[str] = []
    cur = node
    while isinstance(cur, ast.Attribute):
        parts.append(cur.attr)
        cur = cur.value
    if isinstance(cur, ast.Name):
        parts.append(cur.id)
    parts.reverse()
    return ".".join(parts)


def audit_proteus_binding_ast(
    source: str,
    declared_target: str,
    binding_graph: Optional[Mapping[str, Set[str]]] = None,
) -> ProteusAuditResult:
    """Audit Python source for import-level target-protocol incompatibility."""
    graph = binding_graph if binding_graph is not None else DEFAULT_BINDING_GRAPH
    target = declared_target.strip().lower()
    tree = ast.parse(source)

    alias_to_pkg: Dict[str, str] = {}
    imported_pkgs: Set[str] = set()

    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                top_pkg = alias.name.split(".")[0]
                bind_name = alias.asname or top_pkg
                alias_to_pkg[bind_name] = top_pkg
                imported_pkgs.add(top_pkg)
        elif isinstance(node, ast.ImportFrom) and node.module:
            top_pkg = node.module.split(".")[0]
            imported_pkgs.add(top_pkg)
            for alias in node.names:
                if alias.name == "*":
                    continue
                bind_name = alias.asname or alias.name
                alias_to_pkg[bind_name] = top_pkg

    reached_pkgs: Set[str] = set()
    witnesses: List[BindingWitness] = []
    seen_keys: Set[Tuple[int, str, str]] = set()

    for node in ast.walk(tree):
        if isinstance(node, ast.Call):
            root = _root_name(node.func)
            if root and root in alias_to_pkg:
                pkg = alias_to_pkg[root]
                reached_pkgs.add(pkg)
                if pkg in graph and target not in graph[pkg]:
                    sym = _dotted_name(node.func)
                    lineno = int(getattr(node, "lineno", 0))
                    key = (lineno, pkg, sym)
                    if key not in seen_keys:
                        seen_keys.add(key)
                        witnesses.append(
                            BindingWitness(
                                line=lineno,
                                alias=root,
                                package=pkg,
                                call_symbol=sym,
                                declared_target=target,
                                allowed_targets=tuple(sorted(graph[pkg])),
                            )
                        )

    witnesses.sort(key=lambda w: (w.line, w.package, w.call_symbol))
    if not witnesses:
        score = 100
        passed = True
    else:
        score = max(0, 40 - 15 * (len(witnesses) - 1))
        passed = False

    return ProteusAuditResult(
        declared_target=target,
        imported_packages=tuple(sorted(imported_pkgs)),
        reached_packages=tuple(sorted(reached_pkgs)),
        mismatches=tuple(witnesses),
        passed=passed,
        score=score,
    )


# ---------------------------------------------------------------------------
# 2. REFORGE: 6-Stage Structured Verification Evidence Ledger
# ---------------------------------------------------------------------------

REFORGE_STAGES: Tuple[str, ...] = (
    "syntax",
    "functional",
    "behavioral_equiv",
    "off_trigger",
    "security",
    "resource_ppa",
)


@dataclass(frozen=True)
class ReforgeEvidenceResult:
    stage_verdicts: Dict[str, bool]
    missing_stages: Tuple[str, ...]
    failed_stages: Tuple[str, ...]
    all_stages_verified: bool
    single_stage_illusion: bool
    score: int


def audit_reforge_evidence_ledger(
    stage_evidence: Mapping[str, Mapping[str, Any]],
) -> ReforgeEvidenceResult:
    """Validate 6 orthogonal verification stages with non-empty evidence digests."""
    verdicts: Dict[str, bool] = {}
    missing: List[str] = []
    failed: List[str] = []

    for st in REFORGE_STAGES:
        rec = stage_evidence.get(st)
        if rec is None:
            missing.append(st)
            verdicts[st] = False
            continue
        ok = (
            (rec.get("passed") is True)
            and isinstance(rec.get("evidence_id"), str)
            and bool(rec.get("evidence_id").strip())
        )
        verdicts[st] = ok
        if not ok:
            failed.append(st)

    passed_count = sum(1 for v in verdicts.values() if v)
    all_ok = passed_count == len(REFORGE_STAGES)
    illusion = (not all_ok) and (verdicts.get("functional", False) or verdicts.get("security", False))

    if all_ok:
        score = 100
    else:
        score = min(55, int(round(55.0 * passed_count / len(REFORGE_STAGES))))

    return ReforgeEvidenceResult(
        stage_verdicts=verdicts,
        missing_stages=tuple(missing),
        failed_stages=tuple(failed),
        all_stages_verified=all_ok,
        single_stage_illusion=illusion,
        score=score,
    )


# ---------------------------------------------------------------------------
# 3. AdaptR4j: Denominator-Visibility & Unit-Mismatch Resilience Guard
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class AdaptR4jGuardResult:
    total_requests: int
    admitted_requests: int
    rejected_requests: int
    failed_admitted: int
    reported_failure_rate: float
    true_failure_rate: float
    hidden_failure_gap: float
    unit_mismatch_detected: bool
    slo_breaker_violation: bool
    denominator_score: int
    unit_slo_score: int
    passed: bool


def audit_adaptr4j_telemetry_guard(
    total_requests: int,
    admitted_requests: int,
    failed_admitted: int,
    unit_factor_ratio: float,
    slo_latency_ms: float,
    breaker_timeout_ms: float,
    max_hidden_gap: float = 0.05,
    max_true_failure: float = 0.10,
) -> AdaptR4jGuardResult:
    """Detect invisible-rejection denominator bias and unit/SLO misconfigurations."""
    if total_requests <= 0 or admitted_requests < 0 or admitted_requests > total_requests:
        raise ValueError("invalid request counts")
    if failed_admitted < 0 or failed_admitted > admitted_requests:
        raise ValueError("invalid failed_admitted count")
    if slo_latency_ms <= 0.0 or breaker_timeout_ms <= 0.0 or unit_factor_ratio <= 0.0:
        raise ValueError("timing and unit_factor_ratio must be positive")

    rejected = total_requests - admitted_requests
    reported_rate = (failed_admitted / admitted_requests) if admitted_requests > 0 else 0.0
    true_rate = (rejected + failed_admitted) / total_requests
    hidden_gap = max(0.0, true_rate - reported_rate)

    unit_mismatch = abs(unit_factor_ratio - 1.0) > 1e-6
    slo_violation = breaker_timeout_ms < slo_latency_ms

    if hidden_gap <= max_hidden_gap and true_rate <= max_true_failure:
        denom_score = int(round(100.0 - 200.0 * hidden_gap - 100.0 * true_rate))
        denom_score = max(60, min(100, denom_score))
    else:
        denom_score = max(0, min(55, int(round(55.0 * (1.0 - min(1.0, hidden_gap + true_rate))))))

    if (not unit_mismatch) and (not slo_violation):
        ratio_margin = min(1.0, (breaker_timeout_ms - slo_latency_ms) / slo_latency_ms)
        unit_score = max(60, min(100, int(round(80.0 + 20.0 * ratio_margin))))
    else:
        unit_score = 10 if (unit_mismatch and slo_violation) else 35

    passed = (denom_score >= 60) and (unit_score >= 60)
    return AdaptR4jGuardResult(
        total_requests=total_requests,
        admitted_requests=admitted_requests,
        rejected_requests=rejected,
        failed_admitted=failed_admitted,
        reported_failure_rate=round(reported_rate, 6),
        true_failure_rate=round(true_rate, 6),
        hidden_failure_gap=round(hidden_gap, 6),
        unit_mismatch_detected=unit_mismatch,
        slo_breaker_violation=slo_violation,
        denominator_score=denom_score,
        unit_slo_score=unit_score,
        passed=passed,
    )


# ---------------------------------------------------------------------------
# 4. Schur-PSD Vendi Diversity Engine (No ReLU-clipped cosine!)
# ---------------------------------------------------------------------------

def _jacobi_eigenvalues_symmetric(matrix: List[List[float]], max_iter: int = 200) -> List[float]:
    """Pure-Python Jacobi eigenvalue solver for small symmetric matrices."""
    n = len(matrix)
    A = [row[:] for row in matrix]
    for _ in range(max_iter * max(1, n)):
        p, q = 0, 1
        max_val = 0.0
        for i in range(n):
            for j in range(i + 1, n):
                v = abs(A[i][j])
                if v > max_val:
                    max_val = v
                    p, q = i, j
        if max_val < 1e-12:
            break
        diff = A[q][q] - A[p][p]
        if abs(A[p][q]) < 1e-15:
            continue
        if abs(diff) < 1e-15:
            theta = math.pi / 4.0
        else:
            theta = 0.5 * math.atan2(2.0 * A[p][q], diff)
        c = math.cos(theta)
        s = math.sin(theta)
        app, aqq, apq = A[p][p], A[q][q], A[p][q]
        A[p][p] = c * c * app - 2.0 * s * c * apq + s * s * aqq
        A[q][q] = s * s * app + 2.0 * s * c * apq + c * c * aqq
        A[p][q] = 0.0
        A[q][p] = 0.0
        for r in range(n):
            if r != p and r != q:
                arp, arq = A[r][p], A[r][q]
                A[r][p] = c * arp - s * arq
                A[p][r] = A[r][p]
                A[r][q] = s * arp + c * arq
                A[q][r] = A[r][q]
    return sorted([A[i][i] for i in range(n)], reverse=True)


@dataclass(frozen=True)
class SchurVendiResult:
    n_items: int
    min_eigenvalue: float
    vs_1: float
    vs_2: float
    vendi_ring_score: int


def compute_schur_psd_vendi(
    vectors: Sequence[Sequence[float]],
    center: bool = True,
) -> SchurVendiResult:
    """Compute Schur-PSD Vendi VS_1 and VS_2 using K = ((1 + C) / 2)^2."""
    n = len(vectors)
    if n == 0:
        raise ValueError("vectors must be non-empty")
    d = len(vectors[0])
    if d == 0:
        raise ValueError("feature dimension must be positive")

    rows = [[float(x) for x in v] for v in vectors]
    if any(len(r) != d for r in rows):
        raise ValueError("inconsistent vector dimensions")

    if center and n > 1:
        mean = [sum(rows[i][j] for i in range(n)) / n for j in range(d)]
        centered = [[rows[i][j] - mean[j] for j in range(d)] for i in range(n)]
        if all(math.sqrt(sum(x * x for x in r)) > 1e-12 for r in centered):
            rows = centered

    unit: List[List[float]] = []
    for r in rows:
        norm = math.sqrt(sum(x * x for x in r))
        if norm <= 1e-12:
            unit.append([1.0] + [0.0] * (d - 1))
        else:
            unit.append([x / norm for x in r])

    K: List[List[float]] = [[0.0] * n for _ in range(n)]
    for i in range(n):
        K[i][i] = 1.0
        for j in range(i + 1, n):
            dot = sum(unit[i][m] * unit[j][m] for m in range(d))
            dot = max(-1.0, min(1.0, dot))
            kij = (0.5 * (1.0 + dot)) ** 2
            K[i][j] = kij
            K[j][i] = kij

    eigs = _jacobi_eigenvalues_symmetric(K)
    min_eig = min(eigs)
    trace = sum(max(0.0, e) for e in eigs)
    probs = [max(0.0, e) / trace for e in eigs if e > 1e-12]
    entropy = -sum(p * math.log(p) for p in probs)
    vs_1 = math.exp(entropy)
    vs_2 = 1.0 / sum(p * p for p in probs)

    if vs_2 >= 2.50:
        ring_score = max(60, min(100, int(round(60.0 + 20.0 * (vs_2 - 2.50)))))
    else:
        ring_score = max(0, min(55, int(round(55.0 * (vs_2 - 1.0) / 1.50))))

    return SchurVendiResult(
        n_items=n,
        min_eigenvalue=round(min_eig, 10),
        vs_1=round(vs_1, 6),
        vs_2=round(vs_2, 6),
        vendi_ring_score=ring_score,
    )


# ---------------------------------------------------------------------------
# 5. Pure-AST Zero-Call (co_names == ()) 6-Ring Cyclic Supermodular Gate
# ---------------------------------------------------------------------------

def g91_pure_ast_6ring_gate(r0, r1, r2, r3, r4, r5):
    """Zero-call (co_names == ()) 6-ring cyclic supermodular gate."""
    rings = (r0, r1, r2, r3, r4, r5)
    for x in rings:
        if (x is True) or (x is False):
            return -36000
    zero = 0
    for x in rings:
        if x is None:
            return -32000
        if (x * zero) is not zero:
            return -32000
        if (x < 0) or (x > 100):
            return -32000
    for x in rings:
        if x < 60:
            return -29000
    d0 = r0 - 60
    d1 = r1 - 60
    d2 = r2 - 60
    d3 = r3 - 60
    d4 = r4 - 60
    d5 = r5 - 60
    linear = 180 * (d0 + d1 + d2 + d3 + d4 + d5)
    cyclic = 2 * (d0 * d1 + d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d0)
    return 7000 + linear + cyclic


def verify_pure_ast_zero_call(func: Any) -> Dict[str, Any]:
    """Static bytecode co_names audit confirming zero calls/attributes/try."""
    code = func.__code__
    co_names = tuple(code.co_names)
    return {
        "name": func.__name__,
        "co_names": co_names,
        "zero_co_names": len(co_names) == 0,
    }


def run_g91_full_audit(
    source: str,
    declared_target: str,
    stage_evidence: Mapping[str, Mapping[str, Any]],
    total_requests: int,
    admitted_requests: int,
    failed_admitted: int,
    unit_factor_ratio: float,
    slo_latency_ms: float,
    breaker_timeout_ms: float,
    candidate_vectors: Sequence[Sequence[float]],
    lean_integrity_score: int = 100,
    binding_graph: Optional[Mapping[str, Set[str]]] = None,
) -> Dict[str, Any]:
    """Run all 6 rings of ProofGate G91 and return a structured audit receipt."""
    proteus = audit_proteus_binding_ast(source, declared_target, binding_graph)
    reforge = audit_reforge_evidence_ledger(stage_evidence)
    adaptr4j = audit_adaptr4j_telemetry_guard(
        total_requests=total_requests,
        admitted_requests=admitted_requests,
        failed_admitted=failed_admitted,
        unit_factor_ratio=unit_factor_ratio,
        slo_latency_ms=slo_latency_ms,
        breaker_timeout_ms=breaker_timeout_ms,
    )
    vendi = compute_schur_psd_vendi(candidate_vectors)

    r_tuple = (
        proteus.score,
        reforge.score,
        adaptr4j.denominator_score,
        adaptr4j.unit_slo_score,
        vendi.vendi_ring_score,
        lean_integrity_score,
    )
    gate_bps = g91_pure_ast_6ring_gate(*r_tuple)
    digest_payload = f"G91|{declared_target}|{r_tuple}|{gate_bps}".encode("utf-8")
    receipt_sha256 = hashlib.sha256(digest_payload).hexdigest()

    return {
        "gate": "ProofGate-G91",
        "rings": {
            "r0_proteus_binding": proteus.score,
            "r1_reforge_evidence": reforge.score,
            "r2_adaptr4j_denominator": adaptr4j.denominator_score,
            "r3_adaptr4j_unit_slo": adaptr4j.unit_slo_score,
            "r4_schur_vendi": vendi.vendi_ring_score,
            "r5_lean_integrity": lean_integrity_score,
        },
        "gate_bps": gate_bps,
        "accepted": gate_bps >= 7000,
        "proteus": proteus,
        "reforge": reforge,
        "adaptr4j": adaptr4j,
        "vendi": vendi,
        "receipt_sha256": receipt_sha256,
    }
