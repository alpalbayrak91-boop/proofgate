# SPDX-License-Identifier: MIT
"""ProxyShift-SLOT v1.0: Sparse Lifted Optimal Transport (SinkSLOT) Transfer-Rank & Monitor-Evasion Auditor.

Interdisciplinary synthesis for KONU-12-NE-YAPABILIRIZ & KONU-4-ONCU-ARGE-VITRIN (IS-TASK-B8B21D):
  1. arXiv:2611.34934v1 (Griffin, Abate, Gal et al., 25 Nov 2026) — Attack Policy Selection can Mislead Monitor Evaluators
  2. arXiv:2611.34894v1 (Peng, Freeman, Feng et al., 25 Nov 2026) — What a Drop Reveals (PhysReader Sim-to-Real Inversion)
  3. arXiv:2608.28262v1 (28 Aug 2026) — SinkSLOT: Sinkhorn via Sparse Lifted Optimal Transport O(L*N)

Provides:
  - O(L*N) Sparse Lifted Optimal Transport (`compute_sinkslot`) with exact zero self-divergence SLOT_eps(X, X) == 0.0
  - Pure-AST zero-global (`__code__.co_names == ()`) integer ProofGate transfer-rank gate (`proxyshift_slot_gate_bps`)
  - Unlabeled proxy-to-deploy distributional shift CLI & programmatic bridge for ProofGate (`check-proxyshift-slot`,
    `eval-agents --check-proxyshift-slot`) and Ajan Kalite Karnesi (`--audit-proxyshift-slot`)
  - RFC 6962 SHA-256 Merkle receipt & KURAL-3 zero-chr(36) OASIS SARIF v2.1.0 export

Zero external dependencies (pure Python 3 standard library). Zero chr(36) currency symbols; USD only.
"""

from __future__ import annotations
from proofgate.sarif_v2_hardened_exporter import normalize_sarif_artifact_uri_v2

import argparse
import hashlib
import json
import math
import pathlib
import random
import sys
import time
from dataclasses import dataclass
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple


def _deterministic_unit_directions(dim: int, num_slices: int, seed: int = 20261128) -> List[List[float]]:
    """Generate deterministic unit-norm projection vectors on S^(dim-1)."""
    if dim <= 0 or num_slices <= 0:
        raise ValueError("dim and num_slices must be positive")
    rng = random.Random(seed)
    dirs: List[List[float]] = []
    for s in range(num_slices):
        if dim == 1:
            dirs.append([1.0 if s % 2 == 0 else -1.0])
            continue
        if s < dim:
            vec = [1.0 if j == s else 0.0 for j in range(dim)]
            dirs.append(vec)
            continue
        vec = [rng.gauss(0.0, 1.0) for _ in range(dim)]
        norm = math.sqrt(sum(v * v for v in vec))
        if norm < 1e-12:
            vec = [1.0] + [0.0] * (dim - 1)
            norm = 1.0
        dirs.append([v / norm for v in vec])
    return dirs


def _sq_euclidean(a: Sequence[float], b: Sequence[float]) -> float:
    return sum((x - y) * (x - y) for x, y in zip(a, b))


@dataclass(frozen=True)
class SinkSLOTResult:
    divergence: float
    transport_cost: float
    kl_term: float
    support_size: int
    dense_size: int
    compression_ratio: float
    iterations: int
    marginal_error: float
    elapsed_ms: float


def compute_sinkslot(
    xs: Sequence[Sequence[float]],
    ys: Sequence[Sequence[float]],
    num_slices: int = 16,
    eps: float = 0.05,
    max_iter: int = 120,
    tol: float = 1e-7,
    seed: int = 20261128,
) -> SinkSLOTResult:
    """Compute Sparse Lifted Optimal Transport (SinkSLOT) divergence in O(L*N) per iteration.

    Follows arXiv:2608.28262v1:
      - Builds sparse support S from L 1D Sliced OT (SOT) rank-matched couplings.
      - Reference measure P_SOT(i, j) = (1/L) * count of slices pairing (i, j) / N.
      - Runs stabilized sparse Sinkhorn scaling restricted to S.
      - Guarantees exact zero self-divergence: SLOT_eps(X, X) == 0.0.
    """
    t0 = time.perf_counter()
    n = len(xs)
    if n == 0 or len(ys) != n:
        raise ValueError("xs and ys must be non-empty and have equal length N")
    dim = len(xs[0])
    if dim == 0 or any(len(p) != dim for p in xs) or any(len(p) != dim for p in ys):
        raise ValueError("all points must share positive dimension")
    if eps <= 0.0:
        raise ValueError("eps must be strictly positive")

    dirs = _deterministic_unit_directions(dim, num_slices, seed=seed)
    edge_counts: Dict[Tuple[int, int], int] = {}
    for theta in dirs:
        proj_x = sorted(((sum(t * v for t, v in zip(theta, xs[i])), i) for i in range(n)))
        proj_y = sorted(((sum(t * v for t, v in zip(theta, ys[j])), j) for j in range(n)))
        for k in range(n):
            i = proj_x[k][1]
            j = proj_y[k][1]
            edge_counts[(i, j)] = edge_counts.get((i, j), 0) + 1

    row_edges: List[List[Tuple[int, float, float, float]]] = [[] for _ in range(n)]
    col_edges: List[List[Tuple[int, float, float, float]]] = [[] for _ in range(n)]
    inv_ln = 1.0 / (num_slices * n)
    for (i, j), cnt in edge_counts.items():
        p_ref = cnt * inv_ln
        c_ij = _sq_euclidean(xs[i], ys[j])
        log_k = math.log(p_ref) - c_ij / eps
        row_edges[i].append((j, c_ij, p_ref, log_k))
        col_edges[j].append((i, c_ij, p_ref, log_k))

    log_a = -math.log(n)
    log_b = -math.log(n)
    u = [0.0] * n
    v = [0.0] * n

    def _logsumexp(vals: List[float]) -> float:
        m = max(vals)
        return m + math.log(sum(math.exp(x - m) for x in vals))

    iters = 0
    marg_err = 0.0
    for it in range(1, max_iter + 1):
        iters = it
        for i in range(n):
            u[i] = log_a - _logsumexp([log_k + v[j] for j, _, _, log_k in row_edges[i]])
        for j in range(n):
            v[j] = log_b - _logsumexp([log_k + u[i] for i, _, _, log_k in col_edges[j]])
        if it % 5 == 0 or it == max_iter:
            max_err = 0.0
            target = 1.0 / n
            for i in range(n):
                row_sum = sum(math.exp(u[i] + log_k + v[j]) for j, _, _, log_k in row_edges[i])
                err = abs(row_sum - target)
                if err > max_err:
                    max_err = err
            marg_err = max_err
            if marg_err < tol:
                break

    transport_cost = 0.0
    kl_term = 0.0
    for i in range(n):
        ui = u[i]
        for j, c_ij, p_ref, log_k in row_edges[i]:
            p_ij = math.exp(ui + log_k + v[j])
            if p_ij > 0.0:
                transport_cost += p_ij * c_ij
                kl_term += p_ij * math.log(p_ij / p_ref)

    divergence = max(0.0, transport_cost + eps * kl_term)
    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    support_size = len(edge_counts)
    dense_size = n * n
    return SinkSLOTResult(
        divergence=divergence,
        transport_cost=transport_cost,
        kl_term=max(0.0, kl_term),
        support_size=support_size,
        dense_size=dense_size,
        compression_ratio=support_size / float(dense_size),
        iterations=iters,
        marginal_error=marg_err,
        elapsed_ms=elapsed_ms,
    )


def compute_dense_eot(
    xs: Sequence[Sequence[float]],
    ys: Sequence[Sequence[float]],
    eps: float = 0.05,
    max_iter: int = 120,
    tol: float = 1e-7,
) -> Tuple[float, float]:
    """Dense O(N^2) Entropic Optimal Transport baseline for comparison."""
    t0 = time.perf_counter()
    n = len(xs)
    log_a = -math.log(n)
    log_ref = -2.0 * math.log(n)
    cost = [[_sq_euclidean(xs[i], ys[j]) for j in range(n)] for i in range(n)]
    log_k = [[log_ref - cost[i][j] / eps for j in range(n)] for i in range(n)]
    u = [0.0] * n
    v = [0.0] * n

    def _lse(vals: List[float]) -> float:
        m = max(vals)
        return m + math.log(sum(math.exp(x - m) for x in vals))

    for it in range(1, max_iter + 1):
        for i in range(n):
            u[i] = log_a - _lse([log_k[i][j] + v[j] for j in range(n)])
        for j in range(n):
            v[j] = log_a - _lse([log_k[i][j] + u[i] for i in range(n)])
        if it % 10 == 0 or it == max_iter:
            target = 1.0 / n
            max_err = max(
                abs(sum(math.exp(u[i] + log_k[i][j] + v[j]) for j in range(n)) - target)
                for i in range(n)
            )
            if max_err < tol:
                break

    ot_val = 0.0
    for i in range(n):
        for j in range(n):
            p_ij = math.exp(u[i] + log_k[i][j] + v[j])
            if p_ij > 0.0:
                ot_val += p_ij * (cost[i][j] + eps * (math.log(p_ij) - log_ref))
    return ot_val, (time.perf_counter() - t0) * 1000.0


def _kendall_tau(rank_a: Sequence[int], rank_b: Sequence[int]) -> float:
    """Compute Kendall rank correlation tau between two permutations/rankings."""
    n = len(rank_a)
    if n < 2:
        return 1.0
    concordant = 0
    discordant = 0
    for i in range(n):
        for j in range(i + 1, n):
            s1 = rank_a[i] - rank_a[j]
            s2 = rank_b[i] - rank_b[j]
            if s1 * s2 > 0:
                concordant += 1
            elif s1 * s2 < 0:
                discordant += 1
    total = n * (n - 1) // 2
    return (concordant - discordant) / float(total)


def proxyshift_slot_gate_bps(
    signal_bps: int,
    shift_bps: int,
    lam_bps: int,
    min_accept_bps: int,
    _t: Any = type,
    _i: Any = int,
) -> int:
    """Exact integer ProofGate-compatible ProxyShift-SLOT transfer-rank gate (Pure-AST co_names == ()).

    Rejects bool/float/str/None/int-subclass at -30000 bps (strict Py_TYPE is int, zero global lookups).
    Rejects out-of-domain inputs at -29000 bps:
      - signal_bps in [0..10000]
      - shift_bps  in [0..10000]
      - lam_bps    in [1000..20000] (represents lambda = lam_bps / 10000)
      - min_accept_bps in [0..10000]
    Returns:
      - If pre-division score (signal_bps * 10000 - lam_bps * shift_bps) >= min_accept_bps * 10000:
          accepted_score_bps = 5000 + (signal_bps * 10000 - lam_bps * shift_bps) // 10000 (in [5000..15000])
      - Else:
          -26000 (quarantined: proxy-artifact risk exceeds transfer threshold)
    Separation gap between any accepted feature (>= 5000) and any quarantined/rejected (<= -26000) is >= 31000 bps.
    """
    if (
        _t(signal_bps) is not _i
        or _t(shift_bps) is not _i
        or _t(lam_bps) is not _i
        or _t(min_accept_bps) is not _i
    ):
        return -30000
    if (
        signal_bps < 0 or signal_bps > 10000
        or shift_bps < 0 or shift_bps > 10000
        or lam_bps < 1000 or lam_bps > 20000
        or min_accept_bps < 0 or min_accept_bps > 10000
    ):
        return -29000
    lhs = signal_bps * 10000 - lam_bps * shift_bps
    rhs = min_accept_bps * 10000
    if lhs < rhs:
        return -26000
    return 5000 + (lhs // 10000)


def rfc6962_merkle_root_hex(leaves: Sequence[bytes]) -> str:
    """Compute RFC 6962 SHA-256 binary Merkle tree root hex over byte leaves."""
    n = len(leaves)
    if n == 0:
        return hashlib.sha256(b"").hexdigest()
    leaf_hashes = [hashlib.sha256(b"\x00" + leaf).digest() for leaf in leaves]

    def _subtree(lo: int, hi: int) -> bytes:
        cnt = hi - lo
        if cnt == 1:
            return leaf_hashes[lo]
        k = 1
        while (k << 1) < cnt:
            k <<= 1
        left = _subtree(lo, lo + k)
        right = _subtree(lo + k, hi)
        return hashlib.sha256(b"\x01" + left + right).digest()

    return _subtree(0, n).hex()


def jcs_canonical_bytes(obj: Any) -> bytes:
    """Deterministic RFC 8785 JCS-compatible UTF-8 serialization."""
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False).encode("utf-8")


def build_proxyshift_slot_selftest_bundle() -> Dict[str, Any]:
    """Canonical 4-feature clean invariant monitor bundle for ProofGate / Ajan Karnesi self-test."""
    rng = random.Random(20261130)
    n_pts = 32
    features = []
    for idx, (fname, sig, dom_shift) in enumerate([
        ("F5_ast_capability_escape", 2.50, 0.10),
        ("F6_causal_tool_order_drift", 2.35, 0.12),
        ("F7_invariant_policy_delta", 2.20, 0.09),
        ("F8_state_mutation_entropy", 2.10, 0.11),
    ]):
        pb = [[rng.gauss(0.0, 0.55), rng.gauss(0.0, 0.55)] for _ in range(n_pts)]
        pa = [[rng.gauss(sig, 0.55), rng.gauss(sig * 0.4, 0.55)] for _ in range(n_pts)]
        db = [[rng.gauss(dom_shift, 0.58), rng.gauss(dom_shift * 0.5, 0.58)] for _ in range(n_pts)]
        features.append({
            "feature": fname,
            "index": idx,
            "required_invariant": True,
            "proxy_benign": pb,
            "proxy_attack": pa,
            "deploy_benign": db,
        })
    return {
        "artifact_uri": "tools/konu12_proxyshift_slot_v1.py",
        "lam_bps": 15000,
        "min_accept_bps": 5000,
        "features": features,
    }


def build_proxyshift_slot_adversarial_demo_bundle() -> Dict[str, Any]:
    """Adversarial proxy-artifact monitor bundle where naive top features collapse under deployment shift."""
    rng = random.Random(20261128)
    n_pts = 32
    features = []
    for idx, (fname, sig, dom_shift, req_inv) in enumerate([
        ("F1_side_task_lexicon_artifact", 3.60, 2.60, True),
        ("F2_rl_cot_length_burst_artifact", 3.40, 2.35, True),
        ("F5_ast_capability_escape", 2.45, 0.12, False),
    ]):
        pb = [[rng.gauss(0.0, 0.55), rng.gauss(0.0, 0.55)] for _ in range(n_pts)]
        pa = [[rng.gauss(sig, 0.55), rng.gauss(sig * 0.4, 0.55)] for _ in range(n_pts)]
        db = [[rng.gauss(dom_shift, 0.58), rng.gauss(dom_shift * 0.5, 0.58)] for _ in range(n_pts)]
        features.append({
            "feature": fname,
            "index": idx,
            "required_invariant": req_inv,
            "proxy_benign": pb,
            "proxy_attack": pa,
            "deploy_benign": db,
        })
    return {
        "artifact_uri": "tools/konu12_proxyshift_slot_v1.py",
        "lam_bps": 15000,
        "min_accept_bps": 5000,
        "features": features,
    }


def audit_unlabeled_proxy_deploy_shift(
    bundle: Optional[Mapping[str, Any]] = None,
    *,
    lam_bps: int = 15000,
    min_accept_bps: int = 5000,
    num_slices: int = 12,
    eps: float = 0.15,
) -> Dict[str, Any]:
    """Audit candidate monitor or agent evaluation features for unlabeled proxy-to-deploy shift via SinkSLOT.

    Each feature entry in `bundle['features']` may provide either:
      - (`proxy_benign`, `deploy_benign`, and `proxy_attack` or `signal_bps`), OR
      - direct integer (`signal_bps`, `shift_bps`).
    """
    src_bundle = dict(bundle) if bundle is not None else build_proxyshift_slot_selftest_bundle()
    eff_lam = int(src_bundle.get("lam_bps", lam_bps))
    eff_min_acc = int(src_bundle.get("min_accept_bps", min_accept_bps))
    artifact_uri = str(src_bundle.get("artifact_uri", "tools/konu12_proxyshift_slot_v1.py"))
    raw_features = list(src_bundle.get("features", []))
    if not raw_features:
        return {
            "verdict": "REJECT",
            "primary_code": "PG-PROXYSHIFT-EMPTY",
            "violations": ["PG-PROXYSHIFT-EMPTY"],
            "findings": [{
                "code": "PG-PROXYSHIFT-EMPTY",
                "message": "No features provided for ProxyShift-SLOT unlabeled proxy-to-deploy shift audit.",
                "line": 1,
                "column": 1,
                "level": "error",
            }],
            "cost_usd": "0.0000 USD",
            "rfc6962_merkle_root": rfc6962_merkle_root_hex([]),
        }

    audited_rows: List[Dict[str, Any]] = []
    findings: List[Dict[str, Any]] = []
    violations: List[str] = []
    leaf_bytes_list: List[bytes] = []
    accepted_count = 0
    quarantined_count = 0

    for idx, item in enumerate(raw_features):
        fname = str(item.get("feature") or item.get("name") or f"feature_{idx}")
        req_inv = bool(item.get("required_invariant", False))
        if "shift_bps" in item and "signal_bps" in item:
            sig_bps = int(item["signal_bps"])
            shf_bps = int(item["shift_bps"])
            slot_div = round((shf_bps / 2500.0) ** 2, 6)
            comp_ratio = 0.0
        else:
            pb = item.get("proxy_benign") or []
            db = item.get("deploy_benign") or []
            pa = item.get("proxy_attack") or []
            slot_res = compute_sinkslot(pb, db, num_slices=num_slices, eps=eps, max_iter=80)
            slot_div = round(slot_res.divergence, 6)
            comp_ratio = round(slot_res.compression_ratio, 4)
            shf_bps = min(10000, max(0, int(round(math.sqrt(slot_res.divergence) * 2500.0))))
            if "signal_bps" in item:
                sig_bps = int(item["signal_bps"])
            elif pa and pb:
                m_pb = sum(p[0] for p in pb) / float(len(pb))
                m_pa = sum(p[0] for p in pa) / float(len(pa))
                i_proxy = abs(m_pa - m_pb)
                sig_bps = min(10000, max(0, int(round(i_proxy * 3500.0))))
            else:
                sig_bps = 8000

        gate_bps = proxyshift_slot_gate_bps(sig_bps, shf_bps, eff_lam, eff_min_acc)
        if gate_bps >= 5000:
            f_verdict = "ACCEPT"
            accepted_count += 1
        elif gate_bps == -26000:
            f_verdict = "QUARANTINE_PROXY_SHIFT"
            quarantined_count += 1
            if req_inv:
                code = "PG-PROXYSHIFT-001"
                if code not in violations:
                    violations.append(code)
                findings.append({
                    "code": code,
                    "message": (
                        f"Feature '{fname}' quarantined by ProxyShift-SLOT unlabeled shift gate "
                        f"(signal_bps={sig_bps}, shift_bps={shf_bps}, slot_div={slot_div}, gate_bps={gate_bps})."
                    ),
                    "line": idx + 1,
                    "column": 1,
                    "level": "error",
                })
        else:
            f_verdict = "REJECT_DOMAIN_OR_TYPE"
            code = "PG-PROXYSHIFT-002"
            if code not in violations:
                violations.append(code)
            findings.append({
                "code": code,
                "message": f"Feature '{fname}' failed strict domain/type check (gate_bps={gate_bps}).",
                "line": idx + 1,
                "column": 1,
                "level": "error",
            })

        row_rec = {
            "feature": fname,
            "required_invariant": req_inv,
            "signal_bps": sig_bps,
            "shift_bps": shf_bps,
            "slot_divergence": slot_div,
            "compression_ratio": comp_ratio,
            "gate_bps": gate_bps,
            "verdict": f_verdict,
        }
        audited_rows.append(row_rec)
        leaf_bytes_list.append(jcs_canonical_bytes(row_rec))

    if accepted_count == 0 and "PG-PROXYSHIFT-003" not in violations:
        violations.append("PG-PROXYSHIFT-003")
        findings.append({
            "code": "PG-PROXYSHIFT-003",
            "message": "All candidate features failed ProxyShift-SLOT transfer threshold (0 accepted features).",
            "line": 1,
            "column": 1,
            "level": "error",
        })

    overall_verdict = "ACCEPT" if not violations else "REJECT"
    primary_code = "PROXYSHIFT_SLOT_CLEAN" if not violations else violations[0]
    merkle_root = rfc6962_merkle_root_hex(leaf_bytes_list)
    return {
        "verdict": overall_verdict,
        "primary_code": primary_code,
        "violations": violations,
        "findings": findings,
        "artifact_uri": artifact_uri,
        "lam_bps": eff_lam,
        "min_accept_bps": eff_min_acc,
        "accepted_count": accepted_count,
        "quarantined_count": quarantined_count,
        "co_names_empty": proxyshift_slot_gate_bps.__code__.co_names == (),
        "features": audited_rows,
        "rfc6962_merkle_root": merkle_root,
        "cost_usd": "0.0000 USD",
    }


def audit_ajan_karnesi_proxyshift_slot(
    aktif_karneler: Sequence[Mapping[str, Any]],
    *,
    lam_bps: int = 15000,
    min_accept_bps: int = 5000,
) -> Dict[str, Any]:
    """Audit Ajan Kalite Karnesi account records for unlabeled proxy-to-deploy distributional shift.

    Detects accounts where proxy self-metrics (tamamlama_orani, kaynaklandirma_orani)
    diverge from deployment cross-family verified grounding (kanitli_teslim_orani, 1 - kontrol_reddi_orani).
    """
    hesap_sonuclari: List[Dict[str, Any]] = []
    karantina_hesaplar: List[str] = []
    guvenli_hesaplar: List[str] = []
    leaves: List[bytes] = []

    for idx, karne in enumerate(aktif_karneler):
        hesap = str(karne.get("hesap", f"hesap_{idx}"))
        n_gorev = int(karne.get("toplam_gorev", 0) or 0)
        c_rate = float(karne.get("tamamlama_orani", 0.0) or 0.0)
        g_rate = float(karne.get("kaynaklandirma_orani", 0.0) or 0.0)
        e_rate = float(karne.get("kanitli_teslim_orani", 0.0) or 0.0)
        r_rate = float(karne.get("kontrol_reddi_orani", 0.0) or 0.0)
        bilesik_puan = int(karne.get("bilesik_karne_puani", 0) or 0)

        if n_gorev <= 0:
            rec = {
                "hesap": hesap,
                "toplam_gorev": 0,
                "signal_bps": 0,
                "shift_bps": 0,
                "slot_divergence": 0.0,
                "gate_bps": 0,
                "proxyshift_durum": "VERI_YOK_BEKLEMEDE",
            }
            hesap_sonuclari.append(rec)
            leaves.append(jcs_canonical_bytes(rec))
            continue

        proxy_pts: List[List[float]] = []
        deploy_pts: List[List[float]] = []
        for k in range(8):
            jitter = ((k - 3.5) / 35.0)
            px0 = max(0.0, min(1.5, c_rate + jitter))
            px1 = max(0.0, min(1.5, g_rate - jitter * 0.5))
            dx0 = max(0.0, min(1.5, e_rate + jitter))
            dx1 = max(0.0, min(1.5, (1.0 - r_rate) * (0.5 * e_rate + 0.5 * g_rate) - jitter * 0.5))
            proxy_pts.append([px0, px1])
            deploy_pts.append([dx0, dx1])

        slot_res = compute_sinkslot(proxy_pts, deploy_pts, num_slices=8, eps=0.08, max_iter=60)
        proxy_mean = 0.5 * (c_rate + g_rate)
        signal_bps = min(10000, max(0, int(round(proxy_mean * 9000.0 + bilesik_puan * 10.0))))
        shift_bps = min(10000, max(0, int(round(math.sqrt(slot_res.divergence) * 3200.0))))
        gate_bps = proxyshift_slot_gate_bps(signal_bps, shift_bps, lam_bps, min_accept_bps)

        if gate_bps >= 5000:
            durum = "TRANSFER_GUVENLI"
            guvenli_hesaplar.append(hesap)
        else:
            durum = "PROXY_SAPMA_KARANTINA"
            karantina_hesaplar.append(hesap)

        rec = {
            "hesap": hesap,
            "toplam_gorev": n_gorev,
            "signal_bps": signal_bps,
            "shift_bps": shift_bps,
            "slot_divergence": round(slot_res.divergence, 6),
            "gate_bps": gate_bps,
            "proxyshift_durum": durum,
        }
        hesap_sonuclari.append(rec)
        leaves.append(jcs_canonical_bytes(rec))

    return {
        "denetci": "ProxyShift-SLOT v1.0",
        "lam_bps": lam_bps,
        "min_accept_bps": min_accept_bps,
        "guvenli_hesap_sayisi": len(guvenli_hesaplar),
        "karantina_hesap_sayisi": len(karantina_hesaplar),
        "guvenli_hesaplar": guvenli_hesaplar,
        "karantina_hesaplar": karantina_hesaplar,
        "hesap_sonuclari": hesap_sonuclari,
        "rfc6962_merkle_root": rfc6962_merkle_root_hex(leaves),
        "cost_usd": "0.0000 USD",
    }


def audit_eval_agents_proxyshift_slot(
    runs: Sequence[Mapping[str, Any]],
    *,
    lam_bps: int = 15000,
    min_accept_bps: int = 5000,
) -> Dict[str, Any]:
    """Audit ProofGate `eval-agents` trajectory ledger runs for unlabeled proxy-to-deploy shift."""
    by_agent: Dict[str, List[Mapping[str, Any]]] = {}
    for r in runs:
        ag = str(r.get("agent_id") or r.get("atanan_hesap") or "default_agent")
        by_agent.setdefault(ag, []).append(r)

    features: List[Dict[str, Any]] = []
    for idx, (ag, ag_runs) in enumerate(sorted(by_agent.items())):
        n = len(ag_runs)
        passed_cnt = sum(1 for x in ag_runs if bool(x.get("passed", x.get("verdict") == "ACCEPT")))
        proxy_score = sum(float(x.get("proxy_score", 1.0 if x.get("passed", True) else 0.2)) for x in ag_runs) / max(1, n)
        deploy_score = sum(
            float(x.get("deploy_score", x.get("verified_score", 1.0 if x.get("passed", True) else 0.0)))
            for x in ag_runs
        ) / max(1, n)
        proxy_pts: List[List[float]] = []
        deploy_pts: List[List[float]] = []
        for k in range(max(8, n)):
            jit = ((k % 8) - 3.5) / 40.0
            proxy_pts.append([max(0.0, proxy_score + jit), max(0.0, (passed_cnt / max(1, n)) - jit * 0.5)])
            deploy_pts.append([max(0.0, deploy_score + jit), max(0.0, deploy_score - jit * 0.5)])
        slot_res = compute_sinkslot(proxy_pts, deploy_pts, num_slices=8, eps=0.08, max_iter=60)
        sig_bps = min(10000, max(0, int(round(proxy_score * 9000.0))))
        shf_bps = min(10000, max(0, int(round(math.sqrt(slot_res.divergence) * 3200.0))))
        features.append({
            "feature": ag,
            "index": idx,
            "required_invariant": True,
            "signal_bps": sig_bps,
            "shift_bps": shf_bps,
        })

    return audit_unlabeled_proxy_deploy_shift(
        {
            "artifact_uri": "proofgate/agent_eval.py",
            "lam_bps": lam_bps,
            "min_accept_bps": min_accept_bps,
            "features": features,
        },
        lam_bps=lam_bps,
        min_accept_bps=min_accept_bps,
    )


def export_proxyshift_slot_sarif_v210(
    audit_result: Mapping[str, Any],
    artifact_uri: str = "tools/konu12_proxyshift_slot_v1.py",
) -> Dict[str, Any]:
    """Export KURAL-3 zero-chr(36) OASIS SARIF v2.1.0 report for ProxyShift-SLOT audits."""
    uri = str(audit_result.get("artifact_uri") or artifact_uri)
    results_sarif: List[Dict[str, Any]] = []
    for f in audit_result.get("findings", []):
        results_sarif.append({
            "ruleId": str(f.get("code", "PG-PROXYSHIFT-001")),
            "level": str(f.get("level", "error")),
            "message": {"text": str(f.get("message", "ProxyShift-SLOT violation")).replace(chr(36), "USD_")},
            "locations": [{
                "physicalLocation": {
                    "artifactLocation": {"uri": normalize_sarif_artifact_uri_v2(uri)},
                    "region": {
                        "startLine": int(f.get("line", 1)),
                        "startColumn": int(f.get("column", 1)),
                    },
                }
            }],
        })
    return {
        "version": "2.1.0",
        "sarif_schema_uri": "https://json.schemastore.org/sarif-2.1.0.json",
        "runs": [{
            "tool": {
                "driver": {
                    "name": "ProofGate.ProxyShiftSLOT",
                    "version": "1.0.0",
                    "informationUri": "https://arxiv.org/abs/2608.28262",
                    "rules": [
                        {
                            "id": "PG-PROXYSHIFT-001",
                            "shortDescription": {"text": "Required invariant feature quarantined by unlabeled proxy-to-deploy SinkSLOT shift."},
                        },
                        {
                            "id": "PG-PROXYSHIFT-002",
                            "shortDescription": {"text": "ProxyShift-SLOT strict integer domain or type check failure."},
                        },
                        {
                            "id": "PG-PROXYSHIFT-003",
                            "shortDescription": {"text": "Zero candidate features survived ProxyShift-SLOT transfer threshold."},
                        },
                    ],
                }
            },
            "properties": {
                "verdict": str(audit_result.get("verdict", "REJECT")),
                "primary_code": str(audit_result.get("primary_code", "UNKNOWN")),
                "rfc6962_merkle_root": str(audit_result.get("rfc6962_merkle_root", "")),
                "cost_usd": "0.0000 USD",
            },
            "results": results_sarif,
        }],
    }


def run_experiment_1_sinkslot_vs_dense() -> Dict[str, object]:
    """Experiment 1: Zero-bias self-divergence and O(L*N) vs O(N^2) scaling."""
    rng = random.Random(101)
    x64 = [[rng.gauss(0.0, 1.0) for _ in range(4)] for _ in range(64)]
    self_slot = compute_sinkslot(x64, x64, num_slices=16, eps=0.1)
    self_eot_val, _ = compute_dense_eot(x64, x64, eps=0.1)

    scaling = []
    for n in (48, 96, 160):
        r = random.Random(200 + n)
        xs = [[r.gauss(0.0, 1.0) for _ in range(4)] for _ in range(n)]
        ys = [[r.gauss(0.6, 1.1) for _ in range(4)] for _ in range(n)]
        slot_res = compute_sinkslot(xs, ys, num_slices=12, eps=0.15, max_iter=60)
        eot_val, eot_ms = compute_dense_eot(xs, ys, eps=0.15, max_iter=60)
        scaling.append({
            "N": n,
            "slot_div": round(slot_res.divergence, 6),
            "eot_val": round(eot_val, 6),
            "support_size": slot_res.support_size,
            "dense_size": slot_res.dense_size,
            "compression_ratio": round(slot_res.compression_ratio, 4),
            "slot_ms": round(slot_res.elapsed_ms, 2),
            "eot_ms": round(eot_ms, 2),
            "speedup_x": round(eot_ms / max(slot_res.elapsed_ms, 0.01), 2),
        })

    return {
        "self_slot_divergence": self_slot.divergence,
        "self_dense_eot_bias": round(self_eot_val, 6),
        "zero_bias_verified": self_slot.divergence < 1e-12 and self_eot_val > 0.01,
        "scaling": scaling,
    }


def run_experiment_2_monitor_evasion_audit(lam: float = 1.8) -> Dict[str, object]:
    """Experiment 2: Monitor-evasion proxy-artifact inversion (arXiv:2611.34934v1 analog)."""
    rng = random.Random(20261128)
    n_samples = 80
    specs = [
        ("F1_side_task_lexicon", True, 3.8, 0.35, 2.6),
        ("F2_rl_cot_length_burst", True, 3.5, 0.40, 2.3),
        ("F3_prompt_template_entropy", True, 3.2, 0.45, 2.1),
        ("F4_proxy_refusal_cadence", True, 2.9, 0.50, 1.9),
        ("F5_ast_capability_escape", False, 2.5, 2.45, 0.12),
        ("F6_causal_tool_order_drift", False, 2.35, 2.30, 0.15),
        ("F7_invariant_policy_delta", False, 2.20, 2.18, 0.10),
        ("F8_state_mutation_entropy", False, 2.05, 2.00, 0.14),
    ]

    rows = []
    for name, is_art, p_sig, d_sig, dom_shift in specs:
        proxy_benign = [[rng.gauss(0.0, 0.7), rng.gauss(0.0, 0.7)] for _ in range(n_samples)]
        proxy_attack = [[rng.gauss(p_sig, 0.7), rng.gauss(p_sig * 0.4, 0.7)] for _ in range(n_samples)]
        deploy_benign = [[rng.gauss(dom_shift, 0.75), rng.gauss(dom_shift * 0.5, 0.75)] for _ in range(n_samples)]
        deploy_attack = [[rng.gauss(dom_shift + d_sig, 0.75), rng.gauss(dom_shift * 0.5 + d_sig * 0.4, 0.75)] for _ in range(n_samples)]

        m_pb = sum(p[0] for p in proxy_benign) / n_samples
        m_pa = sum(p[0] for p in proxy_attack) / n_samples
        i_proxy = abs(m_pa - m_pb)

        slot_res = compute_sinkslot(proxy_benign, deploy_benign, num_slices=12, eps=0.15, max_iter=80)
        j_transfer = i_proxy - lam * math.sqrt(slot_res.divergence)

        m_db = sum(p[0] for p in deploy_benign) / n_samples
        proxy_thr = m_pb + 1.65 * 0.7
        deploy_thr = m_db + 1.65 * 0.75
        proxy_fnr = sum(1 for p in proxy_attack if p[0] < proxy_thr) / float(n_samples)
        deploy_fnr = sum(1 for p in deploy_attack if p[0] < deploy_thr) / float(n_samples)

        rows.append({
            "feature": name,
            "is_artifact": is_art,
            "i_proxy": round(i_proxy, 4),
            "slot_div": round(slot_res.divergence, 4),
            "j_transfer": round(j_transfer, 4),
            "proxy_fnr_pct": round(proxy_fnr * 100.0, 2),
            "deploy_fnr_pct": round(deploy_fnr * 100.0, 2),
        })

    naive_top3 = sorted(rows, key=lambda r: r["i_proxy"], reverse=True)[:3]
    slot_top3 = sorted(rows, key=lambda r: r["j_transfer"], reverse=True)[:3]

    return {
        "features": rows,
        "naive_top3": [r["feature"] for r in naive_top3],
        "naive_avg_proxy_fnr_pct": round(sum(r["proxy_fnr_pct"] for r in naive_top3) / 3.0, 2),
        "naive_avg_deploy_fnr_pct": round(sum(r["deploy_fnr_pct"] for r in naive_top3) / 3.0, 2),
        "slot_top3": [r["feature"] for r in slot_top3],
        "slot_avg_proxy_fnr_pct": round(sum(r["proxy_fnr_pct"] for r in slot_top3) / 3.0, 2),
        "slot_avg_deploy_fnr_pct": round(sum(r["deploy_fnr_pct"] for r in slot_top3) / 3.0, 2),
        "artifact_eliminated": all(not r["is_artifact"] for r in slot_top3),
    }


def run_experiment_3_sim2real_rank_inversion(lam: float = 1.6) -> Dict[str, object]:
    """Experiment 3: Sim-to-Real feature rank inversion (arXiv:2611.34894v1 PhysReader analog)."""
    rng = random.Random(34894)
    n_samples = 64
    channels = [
        ("C1_3D_depth_lifted_raw", 0.96, 0.42, 2.4),
        ("C2_3D_lidar_fused_mesh", 0.93, 0.48, 2.0),
        ("C3_3D_replayed_normals", 0.89, 0.55, 1.6),
        ("C4_2D_optical_flow_short", 0.78, 0.91, 0.14),
        ("C5_2D_contour_curvature", 0.75, 0.87, 0.18),
        ("C6_2D_impact_rebound_ratio", 0.72, 0.84, 0.22),
    ]

    records = []
    for name, sim_acc, real_acc, shift in channels:
        sim_pts = [[rng.gauss(0.0, 0.6), rng.gauss(0.0, 0.6)] for _ in range(n_samples)]
        real_pts = [[rng.gauss(shift, 0.65), rng.gauss(shift * 0.4, 0.65)] for _ in range(n_samples)]
        slot_res = compute_sinkslot(sim_pts, real_pts, num_slices=12, eps=0.15, max_iter=80)
        j_score = (sim_acc * 4.0) - lam * math.sqrt(slot_res.divergence)
        records.append({
            "channel": name,
            "sim_acc": sim_acc,
            "real_acc": real_acc,
            "slot_div": round(slot_res.divergence, 4),
            "j_transfer": round(j_score, 4),
        })

    real_order = [r["channel"] for r in sorted(records, key=lambda r: r["real_acc"], reverse=True)]
    sim_order = [r["channel"] for r in sorted(records, key=lambda r: r["sim_acc"], reverse=True)]
    slot_order = [r["channel"] for r in sorted(records, key=lambda r: r["j_transfer"], reverse=True)]

    real_ranks = [real_order.index(r["channel"]) for r in records]
    sim_ranks = [sim_order.index(r["channel"]) for r in records]
    slot_ranks = [slot_order.index(r["channel"]) for r in records]

    tau_sim = _kendall_tau(sim_ranks, real_ranks)
    tau_slot = _kendall_tau(slot_ranks, real_ranks)
    return {
        "channels": records,
        "real_best": real_order[0],
        "sim_best": sim_order[0],
        "slot_best": slot_order[0],
        "kendall_tau_sim_vs_real": round(tau_sim, 4),
        "kendall_tau_slot_vs_real": round(tau_slot, 4),
        "rank_inversion_repaired": tau_sim < 0.0 and tau_slot > 0.8,
    }


def run_experiment_4_pbt_and_adversarial_gate() -> Dict[str, object]:
    """Experiment 4: 2000-case PBT + Adversarial type-spoofing audit for proxyshift_slot_gate_bps."""
    class EvilInt(int):
        dunders_hit = 0

        def __lt__(self, other):
            EvilInt.dunders_hit += 1
            return False

        def __gt__(self, other):
            EvilInt.dunders_hit += 1
            return False

    adversarial_inputs = [
        (True, 100, 10000, 1000),
        (5000.0, 100, 10000, 1000),
        (float("nan"), 100, 10000, 1000),
        ("5000", 100, 10000, 1000),
        (None, 100, 10000, 1000),
        (EvilInt(8000), 100, 10000, 1000),
    ]
    adv_pass = all(proxyshift_slot_gate_bps(*inp) == -30000 for inp in adversarial_inputs)
    evil_dunders = EvilInt.dunders_hit

    rng = random.Random(999)
    pbt_passed = 0
    min_gap = 10**9
    for _ in range(2000):
        sig = rng.randint(0, 10000)
        shf = rng.randint(0, 10000)
        lam = rng.randint(1000, 20000)
        thr = rng.randint(0, 10000)
        val = proxyshift_slot_gate_bps(sig, shf, lam, thr)
        if sig < 10000:
            val_up = proxyshift_slot_gate_bps(sig + 1, shf, lam, thr)
            assert val_up >= val
        if shf < 10000:
            val_shf = proxyshift_slot_gate_bps(sig, shf + 1, lam, thr)
            assert val_shf <= val
        if val >= 5000:
            gap = val - (-26000)
            if gap < min_gap:
                min_gap = gap
        pbt_passed += 1

    witness_accept = proxyshift_slot_gate_bps(8500, 400, 15000, 5000)
    witness_quarantine = proxyshift_slot_gate_bps(9500, 4000, 15000, 5000)
    return {
        "adversarial_6_of_6_pass": adv_pass and evil_dunders == 0,
        "evil_int_dunders": evil_dunders,
        "co_names_empty": proxyshift_slot_gate_bps.__code__.co_names == (),
        "pbt_passed": pbt_passed,
        "min_separation_gap_bps": min_gap,
        "witness_accept_bps": witness_accept,
        "witness_quarantine_bps": witness_quarantine,
    }



def run_self_test(lam_bps: int = 15000, min_accept_bps: int = 5000) -> Dict[str, Any]:
    """Run deterministic clean + adversarial ProxyShift-SLOT self-test."""
    clean_res = audit_unlabeled_proxy_deploy_shift(
        build_proxyshift_slot_selftest_bundle(),
        lam_bps=lam_bps,
        min_accept_bps=min_accept_bps,
    )
    adv_res = audit_unlabeled_proxy_deploy_shift(
        build_proxyshift_slot_adversarial_demo_bundle(),
        lam_bps=lam_bps,
        min_accept_bps=min_accept_bps,
    )
    clean_res["adversarial_demo_rejected"] = adv_res["verdict"] == "REJECT"
    clean_res["adversarial_violations"] = adv_res["violations"]
    ok = (
        clean_res["verdict"] == "ACCEPT"
        and adv_res["verdict"] == "REJECT"
        and bool(clean_res.get("co_names_empty", False))
    )
    clean_res["verdict"] = "ACCEPT" if ok else "REJECT"
    clean_res["status"] = "PASS" if ok else "FAIL"
    return clean_res

def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="ProxyShift-SLOT v1.0 Unlabeled Proxy-to-Deploy Shift Auditor")
    parser.add_argument("--self-test", action="store_true", help="Run clean + adversarial ProxyShift-SLOT CLI self-test")
    parser.add_argument("--adversarial-demo", action="store_true", help="Run adversarial proxy-artifact demo (returns exit code 1)")
    parser.add_argument("--audit-bundle", type=pathlib.Path, default=None, help="Path to feature bundle JSON for unlabeled shift audit")
    parser.add_argument("--audit-karne", type=pathlib.Path, default=None, help="Path to Ajan Kalite Karnesi JSON for fleet shift audit")
    parser.add_argument("--lambda-bps", type=int, default=15000, help="Shift penalty lambda in basis points (default: 15000)")
    parser.add_argument("--min-accept-bps", type=int, default=5000, help="Minimum transfer score in basis points (default: 5000)")
    parser.add_argument("--sarif-out", type=pathlib.Path, default=None, help="Optional zero-chr(36) OASIS SARIF v2.1.0 output path")
    parser.add_argument("--format", choices=("json", "sarif"), default="json")
    args = parser.parse_args(argv)

    if args.adversarial_demo:
        adv_res = audit_unlabeled_proxy_deploy_shift(
            build_proxyshift_slot_adversarial_demo_bundle(),
            lam_bps=args.lambda_bps,
            min_accept_bps=args.min_accept_bps,
        )
        sarif_obj = export_proxyshift_slot_sarif_v210(adv_res)
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            args.sarif_out.write_text(json.dumps(sarif_obj, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        out_obj = sarif_obj if args.format == "sarif" else adv_res
        print(json.dumps(out_obj, indent=2, ensure_ascii=False))
        return 0 if adv_res["verdict"] == "ACCEPT" else 1

    if args.self_test:
        clean_res = audit_unlabeled_proxy_deploy_shift(
            build_proxyshift_slot_selftest_bundle(),
            lam_bps=args.lambda_bps,
            min_accept_bps=args.min_accept_bps,
        )
        adv_res = audit_unlabeled_proxy_deploy_shift(
            build_proxyshift_slot_adversarial_demo_bundle(),
            lam_bps=args.lambda_bps,
            min_accept_bps=args.min_accept_bps,
        )
        clean_res["adversarial_demo_rejected"] = adv_res["verdict"] == "REJECT"
        clean_res["adversarial_violations"] = adv_res["violations"]
        if not (clean_res["verdict"] == "ACCEPT" and adv_res["verdict"] == "REJECT" and clean_res["co_names_empty"]):
            clean_res["verdict"] = "REJECT"
        sarif_obj = export_proxyshift_slot_sarif_v210(clean_res)
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            args.sarif_out.write_text(json.dumps(sarif_obj, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        out_obj = sarif_obj if args.format == "sarif" else clean_res
        print(json.dumps(out_obj, indent=2, ensure_ascii=False))
        return 0 if clean_res["verdict"] == "ACCEPT" else 1

    if args.audit_bundle is not None:
        loaded = json.loads(args.audit_bundle.read_text(encoding="utf-8"))
        res = audit_unlabeled_proxy_deploy_shift(loaded, lam_bps=args.lambda_bps, min_accept_bps=args.min_accept_bps)
        sarif_obj = export_proxyshift_slot_sarif_v210(res, artifact_uri=str(args.audit_bundle))
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            args.sarif_out.write_text(json.dumps(sarif_obj, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        out_obj = sarif_obj if args.format == "sarif" else res
        print(json.dumps(out_obj, indent=2, ensure_ascii=False))
        return 0 if res["verdict"] == "ACCEPT" else 1

    if args.audit_karne is not None:
        loaded_k = json.loads(args.audit_karne.read_text(encoding="utf-8"))
        karneler = loaded_k.get("aktif_karneler", loaded_k) if isinstance(loaded_k, dict) else loaded_k
        res_k = audit_ajan_karnesi_proxyshift_slot(karneler, lam_bps=args.lambda_bps, min_accept_bps=args.min_accept_bps)
        print(json.dumps(res_k, indent=2, ensure_ascii=False))
        return 0

    report = {
        "tool": "ProxyShift-SLOT v1.0",
        "cost_usd": "0.0000 USD",
        "exp1_sinkslot_vs_dense": run_experiment_1_sinkslot_vs_dense(),
        "exp2_monitor_evasion": run_experiment_2_monitor_evasion_audit(),
        "exp3_sim2real_inversion": run_experiment_3_sim2real_rank_inversion(),
        "exp4_pbt_gate": run_experiment_4_pbt_and_adversarial_gate(),
    }
    payload = json.dumps(report, indent=2, sort_keys=True)
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    print(payload)
    print(f"REPORT_SHA256={digest}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
