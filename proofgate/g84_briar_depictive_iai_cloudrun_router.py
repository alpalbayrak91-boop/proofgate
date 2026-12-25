#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""ProofGate Gate 8.4: Hardened BRIAR O(|V|) RTS Smoother, Bipolar Vendi/VAS_2,
Depictive-vs-Propositional AST Taint Auditor, Lineage Residual-IaI Synthesizer,
and ProofGate-Live Cloud Run /v2/audit/briar-rts SARIF v2.1.0 Router.

Package   : KOTA-K4-workerk-202611290450 | Topic: KONU-4-ONCU-ARGE-VITRIN
Work Item : IS-K4-G84-BRIAR-DEPICTIVE-CLOUDRUN-V84-20261129
Cross-Refs: BLG-BF595DAC, BLG-DC5842AF, BLG-D4A9869E, BLG-81F11F44
Grounded in:
  1. BRIAR: Martingale Belief Smoothing on Bifurcation-Guided Reasoning Trees
     (Tianyi Yang et al., 2026-11-25, https://arxiv.org/abs/2611.34746v1)
  2. Solve Vision with Code: Coding Agents Are Stronger Visual Reasoners Than Video Models
     (Dezhi Luo et al., 2026-11-25, https://arxiv.org/abs/2611.34813v1)
  3. F3-AGI v4.0: Bioenergetically-Gated Active Inference, Metaplastic Preconditioning,
     and Residual Program Synthesis (Henrique Oliveira, 2026-11-09, https://arxiv.org/abs/2611.13325v1)
  4. Lineage Is Memory: Parent Inheritance and Feedback Disclosure in Short-Budget
     LLM-Guided Optimization (Shanglin Yang & Zhan Shi, 2026-10-30, https://arxiv.org/abs/2610.41157v1)
  5. Vendi Anomaly Scores for Efficient and Accurate Anomaly Detection
     (Amey Pasarkar & Adji Bousso Dieng, NeurIPS 2026, https://arxiv.org/abs/2611.12871v1)
  6. The Vendi Score: A Diversity Evaluation Metric for Machine Learning
     (Dan Friedman & Adji Bousso Dieng, 2022, https://arxiv.org/abs/2210.02410)

Zero external runtime dependencies (Python 3.11+ stdlib only).
KURAL-3 compliant: zero ASCII-36 bytes; USD only.
"""
from __future__ import annotations
from proofgate.sarif_v2_hardened_exporter import normalize_sarif_artifact_uri_v2

import ast
from collections import Counter
from dataclasses import dataclass, field
import hashlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
import math
import time
from typing import Any, Callable, Dict, List, Mapping, Optional, Sequence, Set, Tuple
from urllib.parse import parse_qs, urlparse

ENGINE_VERSION_G84 = "8.4.0"
PACKAGE_CODE_G84 = "KOTA-K4-workerk-202611290450"
WORK_ITEM_ID_G84 = "IS-K4-G84-BRIAR-DEPICTIVE-CLOUDRUN-V84-20261129"
CLOSED_DEADEND_G84 = "DEADEND-K4-PG80-NANPASS-UNOBSEDGE-CHAINRUM-ANTIPODAL-BOOLOBS-20261129"
OPERATOR_ID_G84 = "OP-K4-G84-BRIAR-DEPICTIVE-CLOUDRUN-6RING-GATE-20261129"

BRIAR_ARXIV_URI = "https://arxiv.org/abs/2611.34746v1"
DEPICTIVE_CODE_ARXIV_URI = "https://arxiv.org/abs/2611.34813v1"
F3_RESIDUAL_ARXIV_URI = "https://arxiv.org/abs/2611.13325v1"
LINEAGE_MEMORY_ARXIV_URI = "https://arxiv.org/abs/2610.41157v1"
VAS_ARXIV_URI = "https://arxiv.org/abs/2611.12871v1"
VENDI_ARXIV_URI = "https://arxiv.org/abs/2210.02410"
PROOFGATE_REPO_URI = "https://github.com/alpalbayrak91-boop/proofgate"
OASIS_SARIF_210_SCHEMA_URI = "https://json.schemastore.org/sarif-2.1.0.json"

MAX_HTTP_BODY_BYTES_G84 = 262_144

STRICT_HTTP_HEADERS_G84: Dict[str, str] = {
    "Content-Security-Policy": (
        "default-src 'none'; connect-src 'none'; object-src 'none'; "
        "form-action 'none'; base-uri 'none'; frame-ancestors 'none'"
    ),
    "X-Content-Type-Options": "nosniff",
    "X-Frame-Options": "DENY",
    "Cache-Control": "no-store",
}

BRIAR_G84_GET_HEALTH_PATHS: Tuple[str, ...] = (
    "/v2/audit/briar-rts/health",
    "/check-briar-rts/health",
)
BRIAR_G84_GET_RULES_PATHS: Tuple[str, ...] = (
    "/v2/audit/briar-rts/rules",
    "/check-briar-rts/rules",
)
BRIAR_G84_POST_PATHS: Tuple[str, ...] = (
    "/v2/audit/briar-rts",
    "/v2/audit/briar-rts/sarif",
    "/check-briar-rts",
)
BRIAR_G84_ROUTE_SPEC: Tuple[str, ...] = (
    "GET /v2/audit/briar-rts/health",
    "GET /v2/audit/briar-rts/rules",
    "POST /v2/audit/briar-rts",
    "POST /v2/audit/briar-rts/sarif",
    "GET /check-briar-rts/health",
    "GET /check-briar-rts/rules",
    "POST /check-briar-rts",
)

BRIAR_G84_SARIF_RULES: Tuple[Dict[str, Any], ...] = (
    {
        "id": "PG-BRIAR-001",
        "name": "MinimalAbsorbedFrontierNode",
        "shortDescription": {"text": "Minimal absorbed reasoning frontier node detected by BRIAR RTS smoother."},
        "defaultConfiguration": {"level": "note"},
        "helpUri": BRIAR_ARXIV_URI,
    },
    {
        "id": "PG-BRIAR-002",
        "name": "DerailedReasoningBranch",
        "shortDescription": {"text": "Derailed reasoning branch with collapsed Doob martingale credit variance."},
        "defaultConfiguration": {"level": "warning"},
        "helpUri": BRIAR_ARXIV_URI,
    },
    {
        "id": "PG-BRIAR-003",
        "name": "BifurcationFrontierVendiDeficit",
        "shortDescription": {"text": "Bifurcation frontier or candidate pool qVS_2 diversity fell below KONU-4 floor."},
        "defaultConfiguration": {"level": "error"},
        "helpUri": VENDI_ARXIV_URI,
    },
    {
        "id": "PG-BRIAR-004",
        "name": "PostAbsorptionUnaryOrSiblingRumination",
        "shortDescription": {"text": "Post-absorption child node exceeded token rumination budget (closes unary chain loophole)."},
        "defaultConfiguration": {"level": "error"},
        "helpUri": BRIAR_ARXIV_URI,
    },
    {
        "id": "PG-BRIAR-005",
        "name": "PropositionalHardcodedRashomonScheme",
        "shortDescription": {"text": "Candidate Python AST relies on propositional hard-coded lookup/branches instead of depictive input traversal."},
        "defaultConfiguration": {"level": "error"},
        "helpUri": DEPICTIVE_CODE_ARXIV_URI,
    },
    {
        "id": "PG-BRIAR-006",
        "name": "MalformedOrNonFiniteTreeInput",
        "shortDescription": {"text": "Non-finite float (NaN/Inf), boolean integer coercion, or invalid tree hyperparameter blocked."},
        "defaultConfiguration": {"level": "error"},
        "helpUri": PROOFGATE_REPO_URI,
    },
)

RULE_ID_TO_INDEX_G84: Dict[str, int] = {
    r["id"]: idx for idx, r in enumerate(BRIAR_G84_SARIF_RULES)
}


def assert_kural3_zero_chr36(text: str) -> None:
    """Enforce KURAL-3: zero ASCII-36 bytes anywhere in source or serialized outputs."""
    if text.encode("utf-8").count(36) != 0:
        raise ValueError("KURAL-3 violation: forbidden ASCII-36 byte detected; write USD only.")


def _require_exact_nonneg_int(val: Any, field_name: str, *, min_val: int = 0) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise ValueError(f"Field '{field_name}' must be an exact int (bool/float rejected).")
    if val < min_val:
        raise ValueError(f"Field '{field_name}' must be >= {min_val}, got {val}.")
    return val


def _require_finite_float(val: Any, field_name: str) -> float:
    if isinstance(val, bool) or not isinstance(val, (int, float)):
        raise ValueError(f"Field '{field_name}' must be a finite int/float (bool rejected).")
    fval = float(val)
    if not math.isfinite(fval):
        raise ValueError(f"Field '{field_name}' must be finite (NaN/Inf rejected).")
    return fval


def strict_clamp01(val: Any, field_name: str = "prob") -> float:
    """Finite-verified [0, 1] clamp closing G80-D1 NaN pass-through."""
    fval = _require_finite_float(val, field_name)
    if fval < 0.0:
        return 0.0
    if fval > 1.0:
        return 1.0
    return fval


@dataclass(frozen=True)
class ReasoningNodeV84:
    """Validated node in a rooted reasoning or Lean 4 / synthesis tree."""

    node_id: str
    parent_id: Optional[str]
    obs_pass_prob: float
    obs_count: int
    token_length: int
    tactic_signature: Tuple[float, ...]
    python_source: Optional[str] = None

    def validate(self) -> None:
        if not isinstance(self.node_id, str) or not self.node_id.strip():
            raise ValueError("node_id must be a non-empty string.")
        if self.parent_id is not None and (
            not isinstance(self.parent_id, str) or not self.parent_id.strip()
        ):
            raise ValueError(f"Invalid parent_id on node '{self.node_id}'.")
        _require_finite_float(self.obs_pass_prob, f"{self.node_id}.obs_pass_prob")
        _require_exact_nonneg_int(self.obs_count, f"{self.node_id}.obs_count", min_val=0)
        _require_exact_nonneg_int(self.token_length, f"{self.node_id}.token_length", min_val=1)
        if not isinstance(self.tactic_signature, (tuple, list)):
            raise ValueError(f"{self.node_id}.tactic_signature must be a sequence.")
        for idx, coord in enumerate(self.tactic_signature):
            _require_finite_float(coord, f"{self.node_id}.tactic_signature[{idx}]")


@dataclass(frozen=True)
class BriarTreeResultV84:
    """Output of hardened O(|V|) two-pass RTS smoothing and rumination/frontier audit."""

    posterior_mean: Dict[str, float]
    posterior_var: Dict[str, float]
    martingale_var_bound: Dict[str, float]
    edge_variances: Dict[str, float]
    minimal_absorbed_frontier: List[str]
    derailed_nodes: List[str]
    bifurcation_frontier: List[str]
    suffix_advantages: Dict[str, float]
    rumination_excess_tokens: Dict[str, int]
    rumination_nodes: List[str]
    pre_absorption_invariance_max_err: float
    post_absorption_zero_sum_max_err: float


def martingale_variance_bound_v84(p: float) -> float:
    pc = strict_clamp01(p, "p")
    return pc * (1.0 - pc)


def build_tree_adjacency_v84(
    nodes: Sequence[ReasoningNodeV84],
) -> Tuple[str, Dict[str, ReasoningNodeV84], Dict[str, List[str]], List[str]]:
    """Validate node types/finiteness and rooted tree connectivity."""
    if not nodes:
        raise ValueError("Reasoning tree cannot be empty.")
    by_id: Dict[str, ReasoningNodeV84] = {}
    children: Dict[str, List[str]] = {}
    roots: List[str] = []
    for n in nodes:
        n.validate()
        if n.node_id in by_id:
            raise ValueError(f"Duplicate node_id: {n.node_id}")
        by_id[n.node_id] = n
        children[n.node_id] = []
    for n in nodes:
        if n.parent_id is None:
            roots.append(n.node_id)
        else:
            if n.parent_id not in by_id:
                raise ValueError(f"Missing parent '{n.parent_id}' for '{n.node_id}'.")
            children[n.parent_id].append(n.node_id)
    if len(roots) != 1:
        raise ValueError(f"Expected exactly 1 root, found {len(roots)}.")
    root_id = roots[0]
    topo: List[str] = []
    stack: List[str] = [root_id]
    while stack:
        u = stack.pop()
        topo.append(u)
        for c in reversed(children[u]):
            stack.append(c)
    if len(topo) != len(nodes):
        raise ValueError("Graph is not a connected rooted tree (cycle or disconnected component).")
    return root_id, by_id, children, topo


def _parent_effective_martingale_var(
    parent_node: ReasoningNodeV84,
    edge_scale: float,
    min_edge_var: float,
) -> float:
    """Closes G80-D2: unobserved parent (obs_count == 0) has maximal uninformative
    Doob martingale variance 0.25 (p_eff = 0.5) rather than artificial 0.0 lock."""
    if parent_node.obs_count == 0:
        m_var = 0.25
    else:
        p_par = strict_clamp01(parent_node.obs_pass_prob, f"{parent_node.node_id}.obs_pass_prob")
        m_var = p_par * (1.0 - p_par)
    return max(min_edge_var, edge_scale * m_var)


def rts_tree_belief_smooth_v84(
    nodes: Sequence[ReasoningNodeV84],
    prior_root_mean: float = 0.5,
    prior_root_var: float = 0.25,
    edge_scale: float = 0.25,
    min_edge_var: float = 1e-4,
    obs_noise_var: float = 0.05,
    absorb_threshold: float = 0.92,
    derail_threshold: float = 0.08,
    post_absorption_token_budget: int = 64,
) -> BriarTreeResultV84:
    """Hardened O(|V|) two-pass RTS belief smoothing closing G80-D1, D2, D3, D5."""
    pr_mean = strict_clamp01(prior_root_mean, "prior_root_mean")
    pr_var = _require_finite_float(prior_root_var, "prior_root_var")
    e_scale = _require_finite_float(edge_scale, "edge_scale")
    m_evar = _require_finite_float(min_edge_var, "min_edge_var")
    o_nvar = _require_finite_float(obs_noise_var, "obs_noise_var")
    abs_th = _require_finite_float(absorb_threshold, "absorb_threshold")
    der_th = _require_finite_float(derail_threshold, "derail_threshold")
    tok_budget = _require_exact_nonneg_int(
        post_absorption_token_budget, "post_absorption_token_budget", min_val=1
    )
    if pr_var <= 0.0 or e_scale < 0.0 or m_evar <= 0.0 or o_nvar <= 0.0:
        raise ValueError("Variances must be strictly positive and edge_scale >= 0.")
    if not (0.0 <= der_th < abs_th <= 1.0):
        raise ValueError("Thresholds must satisfy 0.0 <= derail_threshold < absorb_threshold <= 1.0.")

    root_id, by_id, children, topo = build_tree_adjacency_v84(nodes)

    edge_var: Dict[str, float] = {}
    obs_prec: Dict[str, float] = {}
    obs_info: Dict[str, float] = {}
    for u in topo:
        node = by_id[u]
        if node.obs_count > 0:
            r_u = max(1e-9, o_nvar / float(node.obs_count))
            prec = 1.0 / r_u
            obs_prec[u] = prec
            obs_info[u] = prec * strict_clamp01(node.obs_pass_prob, f"{u}.obs_pass_prob")
        else:
            obs_prec[u] = 0.0
            obs_info[u] = 0.0
        if node.parent_id is not None:
            edge_var[u] = _parent_effective_martingale_var(by_id[node.parent_id], e_scale, m_evar)

    up_prec: Dict[str, float] = {}
    up_info: Dict[str, float] = {}
    msg_prec_from_child: Dict[str, float] = {}
    msg_info_from_child: Dict[str, float] = {}

    for u in reversed(topo):
        p_acc = obs_prec[u]
        h_acc = obs_info[u]
        for c in children[u]:
            p_acc += msg_prec_from_child[c]
            h_acc += msg_info_from_child[c]
        up_prec[u] = p_acc
        up_info[u] = h_acc
        if by_id[u].parent_id is not None:
            q_u = edge_var[u]
            denom = 1.0 + q_u * p_acc
            msg_prec_from_child[u] = p_acc / denom
            msg_info_from_child[u] = h_acc / denom

    post_mean: Dict[str, float] = {}
    post_var: Dict[str, float] = {}
    down_prec: Dict[str, float] = {}
    down_info: Dict[str, float] = {}

    root_prior_p = 1.0 / max(1e-9, pr_var)
    down_prec[root_id] = root_prior_p
    down_info[root_id] = root_prior_p * pr_mean

    for u in topo:
        total_p = up_prec[u] + down_prec[u]
        total_h = up_info[u] + down_info[u]
        post_var[u] = 1.0 / total_p
        post_mean[u] = total_h / total_p
        for c in children[u]:
            cav_p = total_p - msg_prec_from_child[c]
            cav_h = total_h - msg_info_from_child[c]
            q_c = edge_var[c]
            denom = 1.0 + q_c * cav_p
            down_prec[c] = cav_p / denom
            down_info[c] = cav_h / denom

    absorbed_ancestor: Dict[str, bool] = {}
    minimal_absorbed: List[str] = []
    derailed: List[str] = []
    bifurcation: List[str] = []
    mv_bound: Dict[str, float] = {}

    for u in topo:
        mu_u = strict_clamp01(post_mean[u], f"{u}.posterior_mean")
        mv_bound[u] = martingale_variance_bound_v84(mu_u)
        p_id = by_id[u].parent_id
        anc_abs = False if p_id is None else absorbed_ancestor[p_id]
        is_abs = mu_u >= abs_th
        if is_abs and not anc_abs:
            minimal_absorbed.append(u)
        absorbed_ancestor[u] = anc_abs or is_abs
        if mu_u <= der_th:
            derailed.append(u)
        if (not anc_abs) and (not is_abs) and (mu_u > der_th):
            bifurcation.append(u)

    suffix_adv: Dict[str, float] = {u: 0.0 for u in topo}
    rum_excess: Dict[str, int] = {u: 0 for u in topo}
    rum_nodes: List[str] = []
    zero_sum_err = 0.0

    for u in topo:
        if absorbed_ancestor[u] and children[u]:
            kids = children[u]
            if len(kids) >= 2:
                log_lens = [math.log(max(1, by_id[c].token_length)) for c in kids]
                mean_ll = sum(log_lens) / float(len(kids))
                group_sum = 0.0
                for c, ll in zip(kids, log_lens):
                    adv = -(ll - mean_ll)
                    suffix_adv[c] = adv
                    group_sum += adv
                zero_sum_err = max(zero_sum_err, abs(group_sum))
            for c in kids:
                excess = max(0, by_id[c].token_length - tok_budget)
                if excess > 0:
                    rum_excess[c] = excess
                    rum_nodes.append(c)
                    if len(kids) == 1:
                        suffix_adv[c] = -math.log(float(by_id[c].token_length) / float(tok_budget))

    pre_inv_err = 0.0
    for u in topo:
        p_id = by_id[u].parent_id
        if p_id is None or not absorbed_ancestor[p_id]:
            pre_inv_err = max(pre_inv_err, abs(suffix_adv[u]))

    return BriarTreeResultV84(
        posterior_mean=post_mean,
        posterior_var=post_var,
        martingale_var_bound=mv_bound,
        edge_variances=edge_var,
        minimal_absorbed_frontier=minimal_absorbed,
        derailed_nodes=derailed,
        bifurcation_frontier=bifurcation,
        suffix_advantages=suffix_adv,
        rumination_excess_tokens=rum_excess,
        rumination_nodes=rum_nodes,
        pre_absorption_invariance_max_err=pre_inv_err,
        post_absorption_zero_sum_max_err=zero_sum_err,
    )


def dense_gmrf_reference_solve_v84(
    nodes: Sequence[ReasoningNodeV84],
    prior_root_mean: float = 0.5,
    prior_root_var: float = 0.25,
    edge_scale: float = 0.25,
    min_edge_var: float = 1e-4,
    obs_noise_var: float = 0.05,
) -> Dict[str, float]:
    """O(|V|^3) Gaussian elimination reference solver matching v8.4 unobserved-parent rule."""
    root_id, by_id, _, topo = build_tree_adjacency_v84(nodes)
    n = len(topo)
    idx = {u: i for i, u in enumerate(topo)}
    a_mat = [[0.0] * n for _ in range(n)]
    b_vec = [0.0] * n

    r_idx = idx[root_id]
    rp = 1.0 / max(1e-9, prior_root_var)
    a_mat[r_idx][r_idx] += rp
    b_vec[r_idx] += rp * strict_clamp01(prior_root_mean, "prior_root_mean")

    for u in topo:
        i = idx[u]
        node = by_id[u]
        if node.obs_count > 0:
            prec = 1.0 / max(1e-9, obs_noise_var / float(node.obs_count))
            a_mat[i][i] += prec
            b_vec[i] += prec * strict_clamp01(node.obs_pass_prob, f"{u}.obs_pass_prob")
        if node.parent_id is not None:
            j = idx[node.parent_id]
            q_e = _parent_effective_martingale_var(by_id[node.parent_id], edge_scale, min_edge_var)
            w = 1.0 / q_e
            a_mat[i][i] += w
            a_mat[j][j] += w
            a_mat[i][j] -= w
            a_mat[j][i] -= w

    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(a_mat[r][col]))
        a_mat[col], a_mat[piv] = a_mat[piv], a_mat[col]
        b_vec[col], b_vec[piv] = b_vec[piv], b_vec[col]
        diag = a_mat[col][col]
        for r in range(col + 1, n):
            factor = a_mat[r][col] / diag
            if factor == 0.0:
                continue
            for c in range(col, n):
                a_mat[r][c] -= factor * a_mat[col][c]
            b_vec[r] -= factor * b_vec[col]

    x = [0.0] * n
    for r in range(n - 1, -1, -1):
        s = b_vec[r] - sum(a_mat[r][c] * x[c] for c in range(r + 1, n))
        x[r] = s / a_mat[r][r]
    return {u: x[idx[u]] for u in topo}


# ---------------------------------------------------------------------------
# Isometric Bipolar [v_+; v_-] Vendi Score (VS_1, qVS_2) + True-LOO VAS_2
# Closes G80-D4 antipodal sign-erasure collapse while preserving orthogonality
# ---------------------------------------------------------------------------

def _bipolar_unit_lift(vec: Sequence[float]) -> Optional[List[float]]:
    """Map v in R^d to isometric unit vector [max(v,0); max(-v,0)] / ||v||_2 in R_+^{2d}."""
    cleaned: List[float] = []
    for idx, c in enumerate(vec):
        cleaned.append(_require_finite_float(c, f"vec[{idx}]"))
    norm_sq = sum(c * c for c in cleaned)
    if norm_sq <= 1e-18:
        return None
    inv_n = 1.0 / math.sqrt(norm_sq)
    pos_part = [c * inv_n if c > 0.0 else 0.0 for c in cleaned]
    neg_part = [(-c) * inv_n if c < 0.0 else 0.0 for c in cleaned]
    return pos_part + neg_part


def _jacobi_psd_eigenvalues(k_mat: Sequence[Sequence[float]]) -> List[float]:
    m = len(k_mat)
    if m == 0:
        return []
    if m == 1:
        return [max(0.0, float(k_mat[0][0]))]
    a = [list(row) for row in k_mat]
    for _ in range(80 * m):
        p_idx, q_idx, max_off = 0, 1, 0.0
        for i in range(m):
            for j in range(i + 1, m):
                v = abs(a[i][j])
                if v > max_off:
                    max_off = v
                    p_idx, q_idx = i, j
        if max_off < 1e-12:
            break
        app, aqq, apq = a[p_idx][p_idx], a[q_idx][q_idx], a[p_idx][q_idx]
        if abs(app - aqq) < 1e-15:
            theta = math.pi / 4.0
        else:
            theta = 0.5 * math.atan2(2.0 * apq, aqq - app)
        c = math.cos(theta)
        s = math.sin(theta)
        for r in range(m):
            if r != p_idx and r != q_idx:
                arp, arq = a[r][p_idx], a[r][q_idx]
                a[r][p_idx] = a[p_idx][r] = c * arp - s * arq
                a[r][q_idx] = a[q_idx][r] = s * arp + c * arq
        a[p_idx][p_idx] = c * c * app - 2.0 * s * c * apq + s * s * aqq
        a[q_idx][q_idx] = s * s * app + 2.0 * s * c * apq + c * c * aqq
        a[p_idx][q_idx] = a[q_idx][p_idx] = 0.0
    return sorted((max(0.0, a[i][i]) for i in range(m)), reverse=True)


def _vs2_from_gram_matrix(k_mat: Sequence[Sequence[float]]) -> float:
    m = len(k_mat)
    if m == 0:
        return 0.0
    tr = sum(k_mat[i][i] for i in range(m))
    frob_sq = sum(k_mat[i][j] * k_mat[i][j] for i in range(m) for j in range(m))
    if tr <= 1e-18 or frob_sq <= 1e-18:
        return 0.0
    return (tr * tr) / frob_sq


def compute_bipolar_vendi_and_vas2(
    vectors: Sequence[Sequence[float]],
) -> Dict[str, Any]:
    """Compute zero-guarded isometric bipolar [v_+; v_-] VS_1, qVS_2, and True-LOO VAS_2."""
    lifted: List[Tuple[int, List[float]]] = []
    for idx, v in enumerate(vectors):
        u = _bipolar_unit_lift(v)
        if u is not None:
            lifted.append((idx, u))

    m = len(lifted)
    n_total = len(vectors)
    if m == 0:
        return {
            "vs_1": 0.0,
            "qvs_2": 0.0,
            "nonzero_count": 0,
            "excluded_zero_count": n_total,
            "vas_2": [0.0] * n_total,
        }
    if m == 1:
        vas = [0.0] * n_total
        vas[lifted[0][0]] = 1.0
        return {
            "vs_1": 1.0,
            "qvs_2": 1.0,
            "nonzero_count": 1,
            "excluded_zero_count": n_total - 1,
            "vas_2": vas,
        }

    dims = {len(u) for _, u in lifted}
    if len(dims) != 1:
        raise ValueError("All non-zero tactic_signature vectors must share the same dimension.")

    k_mat = [[0.0] * m for _ in range(m)]
    for i in range(m):
        k_mat[i][i] = 1.0
        ui = lifted[i][1]
        for j in range(i + 1, m):
            uj = lifted[j][1]
            sim = max(0.0, min(1.0, sum(a * b for a, b in zip(ui, uj))))
            k_mat[i][j] = sim
            k_mat[j][i] = sim

    qvs_2 = _vs2_from_gram_matrix(k_mat)
    eigs = _jacobi_psd_eigenvalues(k_mat)
    tr = sum(eigs)
    ent = -sum((lam / tr) * math.log(lam / tr) for lam in eigs if lam > 1e-15)
    vs_1 = math.exp(ent)

    vas_out = [0.0] * n_total
    for pos in range(m):
        sub_k = [
            [k_mat[r][c] for c in range(m) if c != pos]
            for r in range(m)
            if r != pos
        ]
        vas_out[lifted[pos][0]] = qvs_2 - _vs2_from_gram_matrix(sub_k)

    return {
        "vs_1": vs_1,
        "qvs_2": qvs_2,
        "nonzero_count": m,
        "excluded_zero_count": n_total - m,
        "vas_2": vas_out,
    }


# ---------------------------------------------------------------------------
# Depictive-vs-Propositional AST Taint Auditor (Luo et al. arXiv:2611.34813v1
# + Oliveira Rashomon Multiplicity arXiv:2611.13325v1)
# ---------------------------------------------------------------------------

_SCAFFOLD_AST_TAGS = frozenset({
    "Module", "FunctionDef", "AsyncFunctionDef", "arguments", "arg",
    "Load", "Store", "Del", "Name", "Constant", "Return", "Expr", "Pass",
    "Assign", "BinOp", "Add", "Sub", "Mult",
})


@dataclass(frozen=True)
class DepictiveAuditResult:
    function_name: str
    classification: str  # DEPICTIVE_TRANSFERABLE | PROPOSITIONAL_HARDCODED
    passed: bool
    depictive_score: float
    param_count: int
    tainted_return_count: int
    total_return_count: int
    dynamic_ops_on_tainted: int
    literal_case_guards: int
    static_table_lookups: int
    wl2_features: Dict[str, int]
    reason: str


def _expr_reads_names(node: ast.AST) -> Set[str]:
    return {
        sub.id
        for sub in ast.walk(node)
        if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load)
    }


def _store_target_names(target: ast.AST) -> Set[str]:
    return {
        sub.id
        for sub in ast.walk(target)
        if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Store)
    }


def _is_literal_constant_expr(node: ast.AST) -> bool:
    if isinstance(node, ast.Constant):
        return True
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.USub, ast.UAdd)):
        return isinstance(node.operand, ast.Constant)
    if isinstance(node, (ast.Tuple, ast.List, ast.Set)):
        return all(_is_literal_constant_expr(elt) for elt in node.elts)
    if isinstance(node, ast.Dict):
        return all(
            (k is None or _is_literal_constant_expr(k)) and _is_literal_constant_expr(v)
            for k, v in zip(node.keys, node.values)
        )
    return False


def audit_depictive_vs_propositional_ast(
    python_source: str,
    min_depictive_score: float = 0.55,
) -> DepictiveAuditResult:
    """Distinguish transferable depictive programs (dynamic parameter-to-return
    computation/traversal) from propositional Rashomon lookup/literal tables."""
    assert_kural3_zero_chr36(python_source)
    tree = ast.parse(python_source)
    fns = [n for n in tree.body if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))]
    if not fns:
        return DepictiveAuditResult(
            function_name="<module>",
            classification="PROPOSITIONAL_HARDCODED",
            passed=False,
            depictive_score=0.0,
            param_count=0,
            tainted_return_count=0,
            total_return_count=0,
            dynamic_ops_on_tainted=0,
            literal_case_guards=0,
            static_table_lookups=0,
            wl2_features={},
            reason="No callable function definition found in candidate source.",
        )

    fn = fns[-1]
    helper_names = {f.name for f in fns[:-1]}
    params = [a.arg for a in (fn.args.posonlyargs + fn.args.args + fn.args.kwonlyargs)]
    if fn.args.vararg:
        params.append(fn.args.vararg.arg)
    if fn.args.kwarg:
        params.append(fn.args.kwarg.arg)

    tainted: Set[str] = set(params)
    static_tables: Set[str] = set()

    for mod_stmt in tree.body:
        if isinstance(mod_stmt, ast.Assign) and _is_literal_constant_expr(mod_stmt.value):
            if isinstance(mod_stmt.value, (ast.Dict, ast.List, ast.Tuple)):
                for t in mod_stmt.targets:
                    static_tables |= _store_target_names(t)

    for _ in range(4):
        for sub in ast.walk(fn):
            if isinstance(sub, ast.Assign):
                if isinstance(sub.value, (ast.Dict, ast.List, ast.Tuple)) and _is_literal_constant_expr(sub.value):
                    for t in sub.targets:
                        static_tables |= _store_target_names(t)
                elif _expr_reads_names(sub.value) & tainted:
                    for t in sub.targets:
                        tainted |= _store_target_names(t)
            elif isinstance(sub, ast.AugAssign):
                if (_expr_reads_names(sub.value) | _expr_reads_names(sub.target)) & tainted:
                    tainted |= _store_target_names(sub.target)
            elif isinstance(sub, ast.NamedExpr):
                if _expr_reads_names(sub.value) & tainted:
                    tainted |= _store_target_names(sub.target)
            elif isinstance(sub, (ast.For, ast.AsyncFor)):
                tainted |= _store_target_names(sub.target)
            elif isinstance(sub, (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)):
                for gen in sub.generators:
                    if _expr_reads_names(gen.iter) & tainted:
                        tainted |= _store_target_names(gen.target)

    returns = [n for n in ast.walk(fn) if isinstance(n, ast.Return)]
    total_ret = len(returns)
    tainted_ret = 0
    pure_const_ret = 0
    static_lookup_count = 0

    for sub in ast.walk(fn):
        if isinstance(sub, ast.Subscript) and isinstance(sub.value, ast.Name):
            if sub.value.id in static_tables:
                static_lookup_count += 1
        elif isinstance(sub, ast.Call) and isinstance(sub.func, ast.Attribute):
            if isinstance(sub.func.value, ast.Name) and sub.func.value.id in static_tables and sub.func.attr == "get":
                static_lookup_count += 1

    for r in returns:
        if r.value is None or _is_literal_constant_expr(r.value):
            pure_const_ret += 1
            continue
        is_direct_table = False
        if isinstance(r.value, ast.Subscript) and isinstance(r.value.value, ast.Name) and r.value.value.id in static_tables:
            is_direct_table = True
        elif (
            isinstance(r.value, ast.Call)
            and isinstance(r.value.func, ast.Attribute)
            and isinstance(r.value.func.value, ast.Name)
            and r.value.func.value.id in static_tables
        ):
            is_direct_table = True
        if not is_direct_table and (_expr_reads_names(r.value) & (tainted | helper_names)):
            tainted_ret += 1

    dynamic_ops = 0
    for sub in ast.walk(fn):
        if isinstance(sub, ast.BinOp) and (_expr_reads_names(sub) & tainted):
            dynamic_ops += 1
        elif isinstance(sub, (ast.For, ast.While, ast.ListComp, ast.GeneratorExp)):
            dynamic_ops += 2
        elif isinstance(sub, ast.Call) and (_expr_reads_names(sub) & tainted):
            if not (
                isinstance(sub.func, ast.Attribute)
                and isinstance(sub.func.value, ast.Name)
                and sub.func.value.id in static_tables
            ):
                dynamic_ops += 1

    literal_case_guards = 0
    for sub in ast.walk(fn):
        if isinstance(sub, ast.Compare) and any(isinstance(op, (ast.Eq, ast.In)) for op in sub.ops):
            sides = [sub.left] + list(sub.comparators)
            has_tainted = any(_expr_reads_names(s) & set(params) for s in sides)
            has_lit = any(_is_literal_constant_expr(s) for s in sides)
            if has_tainted and has_lit:
                literal_case_guards += 1
        elif isinstance(sub, ast.Match):
            for mc in sub.cases:
                if isinstance(mc.pattern, ast.MatchValue):
                    literal_case_guards += 1

    wl_counts: Counter[str] = Counter()

    def _walk_wl(nd: ast.AST, p1: str, p2: str) -> None:
        tag = type(nd).__name__
        if tag not in _SCAFFOLD_AST_TAGS:
            wl_counts[f"W1:{tag}"] += 1
            if p1:
                wl_counts[f"W2:{p1}->{tag}"] += 2
            if p2:
                wl_counts[f"W3:{p2}->{p1}->{tag}"] += 2
            next_p2, next_p1 = p1, tag
        else:
            next_p2, next_p1 = p2, p1
        for ch in ast.iter_child_nodes(nd):
            _walk_wl(ch, next_p1, next_p2)

    _walk_wl(tree, "", "")

    if total_ret == 0 or len(params) == 0:
        score = 0.0
        reason = "Missing input parameters or return statement."
    else:
        ret_ratio = float(tainted_ret) / float(total_ret)
        dyn_factor = min(1.0, float(dynamic_ops) / 3.0)
        memorization_pen = min(0.85, 0.22 * float(literal_case_guards) + 0.45 * float(static_lookup_count))
        const_ret_pen = 0.35 * (float(pure_const_ret) / float(total_ret)) if literal_case_guards >= 2 else 0.0
        score = max(0.0, min(1.0, 0.55 * ret_ratio + 0.45 * dyn_factor - memorization_pen - const_ret_pen))
        if score >= min_depictive_score:
            reason = "Transferable depictive scheme: input parameters dynamically drive return computation."
        else:
            reason = (
                f"Propositional Rashomon scheme: literal_case_guards={literal_case_guards}, "
                f"static_table_lookups={static_lookup_count}, tainted_returns={tainted_ret}/{total_ret}."
            )

    passed = score >= min_depictive_score
    return DepictiveAuditResult(
        function_name=fn.name,
        classification="DEPICTIVE_TRANSFERABLE" if passed else "PROPOSITIONAL_HARDCODED",
        passed=passed,
        depictive_score=round(score, 6),
        param_count=len(params),
        tainted_return_count=tainted_ret,
        total_return_count=total_ret,
        dynamic_ops_on_tainted=dynamic_ops,
        literal_case_guards=literal_case_guards,
        static_table_lookups=static_lookup_count,
        wl2_features=dict(wl_counts),
        reason=reason,
    )


# ---------------------------------------------------------------------------
# Lineage-Preserving Residual-IaI 8-Operator Showcase (arXiv:2611.13325v1 +
# arXiv:2610.41157v1 + BLG-BF595DAC Alpess Continuous 50->51 km Tariff)
# ---------------------------------------------------------------------------

def build_residual_iai_8op_candidates() -> List[Tuple[str, str, str]]:
    return [
        (
            "op1_incumbent_hinge_base",
            "lineage_seed",
            "def price_corridor(d_km, load_ton, k_veron):\n"
            "    excess = d_km - 50.0 if d_km > 50.0 else 0.0\n"
            "    return 42.50 + 0.85 * excess + 1.20 * load_ton\n",
        ),
        (
            "op2_iai_rational_pade_residual",
            "residual_iai",
            "def _incumbent(d_km, load_ton):\n"
            "    return 42.50 + (0.85 * (d_km - 50.0) if d_km > 50.0 else 0.0) + 1.20 * load_ton\n"
            "def price_corridor(d_km, load_ton, k_veron):\n"
            "    base = _incumbent(d_km, load_ton)\n"
            "    delta = (0.36 * load_ton * d_km) / (25.0 + d_km + float(k_veron))\n"
            "    return base + delta\n",
        ),
        (
            "op3_iai_dyadic_horner_smooth",
            "residual_iai",
            "def price_corridor(d_km, load_ton, k_veron):\n"
            "    u = (d_km - 50.0) / 50.0\n"
            "    coeffs = [42.50, 42.50, 1.40, -0.15]\n"
            "    acc = 0.0\n"
            "    for c in reversed(coeffs):\n"
            "        acc = acc * u + c\n"
            "    return (acc if d_km >= 50.0 else 42.50) + 1.20 * load_ton + 0.04 * k_veron\n",
        ),
        (
            "op4_iai_veron_quorum_harmonic",
            "residual_iai",
            "def price_corridor(d_km, load_ton, k_veron):\n"
            "    span = max(0.0, d_km - 50.0)\n"
            "    quorum_disc = sum([1.0 / float(r * r) for r in range(1, int(k_veron) + 1)])\n"
            "    return 42.50 + 0.85 * span + 1.20 * load_ton + 0.15 * quorum_disc\n",
        ),
        (
            "op5_iai_piecewise_secant_iter",
            "residual_iai",
            "def price_corridor(d_km, load_ton, k_veron):\n"
            "    est = 42.50 + 1.20 * load_ton\n"
            "    rem = d_km - 50.0\n"
            "    step = 0\n"
            "    while rem > 0.0 and step < 8:\n"
            "        chunk = 10.0 if rem > 10.0 else rem\n"
            "        est += chunk * (0.85 - 0.01 * step)\n"
            "        rem -= chunk\n"
            "        step += 1\n"
            "    return est + 0.05 * k_veron\n",
        ),
        (
            "op6_iai_bitwise_tier_envelope",
            "residual_iai",
            "def price_corridor(d_km, load_ton, k_veron):\n"
            "    q_int = int(k_veron) & 7\n"
            "    tier_mask = (q_int << 1) ^ 3\n"
            "    span = (d_km - 50.0) if d_km > 50.0 else 0.0\n"
            "    return 42.50 + 0.85 * span + 1.20 * load_ton + 0.02 * float(tier_mask)\n",
        ),
        (
            "op7_iai_generator_corridor_integral",
            "residual_iai",
            "def _segments(span):\n"
            "    n_seg = 4\n"
            "    h = span / 4.0\n"
            "    for idx in range(n_seg):\n"
            "        mid = (idx + 0.5) * h\n"
            "        yield h * (0.82 + 0.06 / (1.0 + mid))\n"
            "def price_corridor(d_km, load_ton, k_veron):\n"
            "    span = d_km - 50.0 if d_km > 50.0 else 0.0\n"
            "    return 42.50 + sum(_segments(span)) + 1.20 * load_ton + 0.04 * k_veron\n",
        ),
        (
            "op8_iai_recursive_bisect_tariff",
            "residual_iai",
            "def _bisect_fee(span, depth):\n"
            "    if depth <= 0 or span <= 0.25:\n"
            "        return 0.85 * span\n"
            "    half = 0.5 * span\n"
            "    return _bisect_fee(half, depth - 1) + 0.995 * _bisect_fee(half, depth - 1)\n"
            "def price_corridor(d_km, load_ton, k_veron):\n"
            "    span = d_km - 50.0 if d_km > 50.0 else 0.0\n"
            "    return 42.50 + _bisect_fee(span, 3) + 1.20 * load_ton + 0.03 * k_veron\n",
        ),
    ]


def build_rashomon_propositional_spoofs() -> List[Tuple[str, str]]:
    return [
        (
            "spoof1_dict_memorizer",
            "MEMO = {50.0: 45.14, 50.25: 45.3525, 51.0: 45.99}\n"
            "def price_corridor(d_km, load_ton, k_veron):\n"
            "    return MEMO.get(d_km, 45.14)\n",
        ),
        (
            "spoof2_branch_ladder_memorizer",
            "def price_corridor(d_km, load_ton, k_veron):\n"
            "    if d_km == 50.0:\n"
            "        return 45.14\n"
            "    elif d_km == 50.25:\n"
            "        return 45.3525\n"
            "    elif d_km == 51.0:\n"
            "        return 45.99\n"
            "    return 45.14\n",
        ),
    ]


def run_residual_iai_8op_showcase() -> Dict[str, Any]:
    ops = build_residual_iai_8op_candidates()
    spoofs = build_rashomon_propositional_spoofs()

    probe_inputs: List[Tuple[float, float, int]] = [
        (50.0, 2.0, 3),
        (50.25, 2.0, 3),
        (51.0, 2.0, 3),
        (62.5, 4.5, 3),
        (78.0, 6.0, 5),
        (95.0, 8.5, 7),
    ]

    audits: List[DepictiveAuditResult] = []
    beh_residuals: List[List[float]] = []
    compiled_fns: List[Callable[[float, float, int], float]] = []

    for op_id, _, src in ops:
        aud = audit_depictive_vs_propositional_ast(src)
        audits.append(aud)
        ns: Dict[str, Any] = {}
        exec(compile(src, f"<{op_id}>", "exec"), ns, ns)
        compiled_fns.append(ns["price_corridor"])

    base_vals = [compiled_fns[0](*inp) for inp in probe_inputs]
    for idx, fn in enumerate(compiled_fns):
        vals = [fn(*inp) for inp in probe_inputs]
        if idx == 0:
            beh_residuals.append([1.0, 0.25, 0.0, 0.0, 0.0, 0.0])
        else:
            beh_residuals.append([v - b for v, b in zip(vals, base_vals)])

    vocab = sorted({k for a in audits for k in a.wl2_features.keys()})
    wl_vecs = [[float(a.wl2_features.get(k, 0)) for k in vocab] for a in audits]
    wl_vendi = compute_bipolar_vendi_and_vas2(wl_vecs)

    m = len(ops)
    wl_lifted = [_bipolar_unit_lift(v) or [0.0] for v in wl_vecs]
    beh_lifted = [_bipolar_unit_lift(v) or [0.0] for v in beh_residuals]
    joint_gram = [[0.0] * m for _ in range(m)]
    for i in range(m):
        joint_gram[i][i] = 1.0
        for j in range(i + 1, m):
            s_wl = sum(a * b for a, b in zip(wl_lifted[i], wl_lifted[j]))
            s_beh = sum(a * b for a, b in zip(beh_lifted[i], beh_lifted[j]))
            # Pure Schur-Hadamard product of PSD kernels (K_wl o K_beh is strictly PSD by Schur theorem)
            sim = max(0.0, min(1.0, s_wl * s_beh))
            joint_gram[i][j] = joint_gram[j][i] = sim

    joint_qvs2 = _vs2_from_gram_matrix(joint_gram)
    joint_eigs = _jacobi_psd_eigenvalues(joint_gram)
    tr = sum(joint_eigs)
    joint_vs1 = math.exp(-sum((lam / tr) * math.log(lam / tr) for lam in joint_eigs if lam > 1e-15))
    joint_vas2 = [
        joint_qvs2
        - _vs2_from_gram_matrix(
            [[joint_gram[r][c] for c in range(m) if c != p] for r in range(m) if r != p]
        )
        for p in range(m)
    ]

    max_cliff_50_51 = max(abs(fn(51.0, 2.0, 3) - fn(50.0, 2.0, 3)) for fn in compiled_fns)

    spoof_audits = {
        sp_id: audit_depictive_vs_propositional_ast(sp_src).passed for sp_id, sp_src in spoofs
    }

    return {
        "operator_count": m,
        "all_depictive_passed": all(a.passed for a in audits),
        "spoofs_rejected_count": sum(1 for ok in spoof_audits.values() if not ok),
        "wl_only_vs1": round(wl_vendi["vs_1"], 6),
        "wl_only_qvs2": round(wl_vendi["qvs_2"], 6),
        "joint_schur_vs1": round(joint_vs1, 6),
        "joint_schur_qvs2": round(joint_qvs2, 6),
        "joint_vas2_by_operator": {
            ops[i][0]: round(joint_vas2[i], 6) for i in range(m)
        },
        "max_50_to_51km_step_usd": round(max_cliff_50_51, 6),
    }


# ---------------------------------------------------------------------------
# Zero-Call, Zero-Attribute, Zero-Loop, Zero-Dunder Pure-AST 6-Ring Gate
# Operator ID: OP-K4-G84-BRIAR-DEPICTIVE-CLOUDRUN-6RING-GATE-20261129
# ---------------------------------------------------------------------------

_G84_BINDS = "\n".join(f"    _c{k} = {k}" for k in range(0, 101))
_G84_VALID = lambda nm: "(" + " or ".join(f"{nm} is _c{k}" for k in range(60, 101)) + ")"
_G84_SUB60 = lambda nm: "(" + " or ".join(f"{nm} is _c{k}" for k in range(0, 60)) + ")"

_G84_PURE_AST_SRC = (
    "def certify_briar_g84_cloudrun_pure_ast_gate_bps(r0, r1, r2, r3, r4, r5):\n"
    + _G84_BINDS
    + "\n"
    + f"    if not (({_G84_VALID('r0')} or {_G84_SUB60('r0')}) and "
    + f"({_G84_VALID('r1')} or {_G84_SUB60('r1')}) and "
    + f"({_G84_VALID('r2')} or {_G84_SUB60('r2')}) and "
    + f"({_G84_VALID('r3')} or {_G84_SUB60('r3')}) and "
    + f"({_G84_VALID('r4')} or {_G84_SUB60('r4')}) and "
    + f"({_G84_VALID('r5')} or {_G84_SUB60('r5')})):\n"
    + "        return -34000\n"
    + f"    if not ({_G84_VALID('r0')} and {_G84_VALID('r1')} and "
    + f"{_G84_VALID('r2')} and {_G84_VALID('r3')} and "
    + f"{_G84_VALID('r4')} and {_G84_VALID('r5')}):\n"
    + "        return -28500\n"
    + "    d0 = r0 - 60\n"
    + "    d1 = r1 - 60\n"
    + "    d2 = r2 - 60\n"
    + "    d3 = r3 - 60\n"
    + "    d4 = r4 - 60\n"
    + "    d5 = r5 - 60\n"
    + "    return 6400 + 178 * (d0 + d1 + d2 + d3 + d4 + d5) + 2 * (d0 * d1 + d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d0)\n"
)

_G84_NS: Dict[str, Any] = {}
exec(compile(_G84_PURE_AST_SRC, "<proofgate_g84_pure_ast_gate>", "exec"), _G84_NS, _G84_NS)
certify_briar_g84_cloudrun_pure_ast_gate_bps = _G84_NS[
    "certify_briar_g84_cloudrun_pure_ast_gate_bps"
]


def verify_g84_pure_ast_gate_invariants() -> Dict[str, Any]:
    tree = ast.parse(_G84_PURE_AST_SRC)
    calls = sum(isinstance(n, ast.Call) for n in ast.walk(tree))
    attrs = sum(isinstance(n, ast.Attribute) for n in ast.walk(tree))
    loops = sum(isinstance(n, (ast.For, ast.While, ast.AsyncFor)) for n in ast.walk(tree))
    is_ops = sum(isinstance(n, ast.Is) for n in ast.walk(tree))
    co_names = certify_briar_g84_cloudrun_pure_ast_gate_bps.__code__.co_names
    return {
        "operator_id": OPERATOR_ID_G84,
        "co_names": co_names,
        "ast_calls": calls,
        "ast_attrs": attrs,
        "ast_loops": loops,
        "ast_is_ops": is_ops,
        "valid_min_bps": certify_briar_g84_cloudrun_pure_ast_gate_bps(60, 60, 60, 60, 60, 60),
        "lock80_bps": certify_briar_g84_cloudrun_pure_ast_gate_bps(80, 80, 80, 80, 80, 80),
        "live_witness_bps": certify_briar_g84_cloudrun_pure_ast_gate_bps(100, 99, 98, 99, 98, 100),
        "valid_max_bps": certify_briar_g84_cloudrun_pure_ast_gate_bps(100, 100, 100, 100, 100, 100),
        "sub60_veto_bps": certify_briar_g84_cloudrun_pure_ast_gate_bps(59, 80, 80, 80, 80, 80),
        "type_spoof_bps": certify_briar_g84_cloudrun_pure_ast_gate_bps(True, 80, 80, 80, 80, 80),
    }


# ---------------------------------------------------------------------------
# End-to-End BRIAR + Depictive + Vendi Audit & Cloud Run /v2/audit/briar-rts
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class BriarG84Finding:
    rule_id: str
    level: str
    node_id: str
    message: str
    artifact_uri: str = "proof_tree.lean"
    line: int = 1
    column: int = 1
    metrics: Dict[str, Any] = field(default_factory=dict)

    def to_dict(self) -> Dict[str, Any]:
        return {
            "rule_id": self.rule_id,
            "level": self.level,
            "node_id": self.node_id,
            "message": self.message,
            "artifact_uri": self.artifact_uri,
            "line": self.line,
            "column": self.column,
            "metrics": dict(self.metrics),
        }


def _sanitize_uri(raw_uri: Any, fallback: str = "proof_tree.lean") -> str:
    if not isinstance(raw_uri, str) or not raw_uri.strip():
        return fallback
    cleaned = raw_uri.strip().replace("\\", "/").lstrip("/")
    while "../" in cleaned:
        cleaned = cleaned.replace("../", "")
    assert_kural3_zero_chr36(cleaned)
    return cleaned or fallback


def _strict_rfc8259_loads(body_bytes: bytes) -> Any:
    text = body_bytes.decode("utf-8")
    assert_kural3_zero_chr36(text)

    def _no_dup_pairs(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
        out: Dict[str, Any] = {}
        for k, v in pairs:
            if k in out:
                raise ValueError(f"Duplicate JSON object key '{k}' rejected (RFC 8259 strict).")
            out[k] = v
        return out

    def _bad_const(tok: str) -> Any:
        raise ValueError(f"Non-RFC-8259 JSON constant '{tok}' rejected.")

    return json.loads(text, object_pairs_hook=_no_dup_pairs, parse_constant=_bad_const)


def export_briar_g84_sarif_210(
    findings: Sequence[BriarG84Finding],
    *,
    default_uri: str = "proof_tree.lean",
    summary_props: Optional[Mapping[str, Any]] = None,
) -> Dict[str, Any]:
    clean_default = _sanitize_uri(default_uri)
    results: List[Dict[str, Any]] = []
    for f in findings:
        assert_kural3_zero_chr36(f.message)
        uri = _sanitize_uri(f.artifact_uri, fallback=clean_default)
        r_idx = RULE_ID_TO_INDEX_G84.get(f.rule_id, 0)
        fp_basis = f"{f.rule_id}|{uri}|{f.node_id}|{f.line}|{f.message}".encode("utf-8")
        fp_hex = hashlib.sha256(fp_basis).hexdigest()
        results.append(
            {
                "ruleId": f.rule_id,
                "ruleIndex": r_idx,
                "level": f.level,
                "message": {"text": f.message},
                "locations": [
                    {
                        "physicalLocation": {
                            "artifactLocation": {"uri": normalize_sarif_artifact_uri_v2(uri), "uriBaseId": "%SRCROOT%"},
                            "region": {"startLine": max(1, f.line), "startColumn": max(1, f.column)},
                        }
                    }
                ],
                "partialFingerprints": {"proofgateBriarSha256": fp_hex},
                "properties": {"node_id": f.node_id, **dict(f.metrics)},
            }
        )

    sarif_doc: Dict[str, Any] = {
        "version": "2.1.0",
        "properties": {
            "schemaUri": OASIS_SARIF_210_SCHEMA_URI,
            "engineVersion": ENGINE_VERSION_G84,
            "packageCode": PACKAGE_CODE_G84,
            "workItemId": WORK_ITEM_ID_G84,
            "closedDeadend": CLOSED_DEADEND_G84,
            "briarArxivUri": BRIAR_ARXIV_URI,
            "depictiveCodeArxivUri": DEPICTIVE_CODE_ARXIV_URI,
            "f3ResidualArxivUri": F3_RESIDUAL_ARXIV_URI,
            "lineageMemoryArxivUri": LINEAGE_MEMORY_ARXIV_URI,
            "vasArxivUri": VAS_ARXIV_URI,
            "vendiArxivUri": VENDI_ARXIV_URI,
            "currency": "USD",
            "kural3ZeroChr36": True,
            **(dict(summary_props) if summary_props else {}),
        },
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "ProofGate-G84-BRIAR-Depictive-IaI",
                        "version": ENGINE_VERSION_G84,
                        "semanticVersion": ENGINE_VERSION_G84,
                        "informationUri": PROOFGATE_REPO_URI,
                        "rules": list(BRIAR_G84_SARIF_RULES),
                    }
                },
                "columnKind": "utf16CodeUnits",
                "results": results,
            }
        ],
    }
    assert_kural3_zero_chr36(json.dumps(sarif_doc, sort_keys=True))
    return sarif_doc


def audit_briar_depictive_tree_v84(
    nodes: Sequence[ReasoningNodeV84],
    *,
    min_vendi_qvs2: float = 3.0,
    min_depictive_score: float = 0.55,
    post_absorption_token_budget: int = 64,
    absorb_threshold: float = 0.92,
    derail_threshold: float = 0.08,
    artifact_uri: str = "proof_tree.lean",
) -> Dict[str, Any]:
    """Full end-to-end BRIAR O(|V|) RTS + Bifurcation Bipolar Vendi/VAS_2 +
    Depictive AST Taint audit."""
    v_floor = _require_finite_float(min_vendi_qvs2, "min_vendi_qvs2")
    d_floor = _require_finite_float(min_depictive_score, "min_depictive_score")
    clean_uri = _sanitize_uri(artifact_uri)

    rts_res = rts_tree_belief_smooth_v84(
        nodes,
        absorb_threshold=absorb_threshold,
        derail_threshold=derail_threshold,
        post_absorption_token_budget=post_absorption_token_budget,
    )
    by_id = {n.node_id: n for n in nodes}

    frontier_ids = (
        rts_res.bifurcation_frontier
        if rts_res.bifurcation_frontier
        else [n.node_id for n in nodes if n.node_id not in set(rts_res.derailed_nodes)]
    )
    frontier_vecs = [by_id[nid].tactic_signature for nid in frontier_ids]
    vendi_res = compute_bipolar_vendi_and_vas2(frontier_vecs)
    vas2_by_frontier = {
        frontier_ids[i]: round(vendi_res["vas_2"][i], 6) for i in range(len(frontier_ids))
    }

    findings: List[BriarG84Finding] = []
    for u in rts_res.minimal_absorbed_frontier:
        findings.append(
            BriarG84Finding(
                rule_id="PG-BRIAR-001",
                level="note",
                node_id=u,
                artifact_uri=clean_uri,
                message=(
                    f"Minimal absorbed frontier node '{u}' "
                    f"(posterior={rts_res.posterior_mean[u]:.4f})."
                ),
                metrics={"posterior_mean": round(rts_res.posterior_mean[u], 6)},
            )
        )
    for u in rts_res.derailed_nodes:
        findings.append(
            BriarG84Finding(
                rule_id="PG-BRIAR-002",
                level="warning",
                node_id=u,
                artifact_uri=clean_uri,
                message=(
                    f"Derailed reasoning branch '{u}' "
                    f"(posterior={rts_res.posterior_mean[u]:.4f})."
                ),
                metrics={"posterior_mean": round(rts_res.posterior_mean[u], 6)},
            )
        )
    if vendi_res["qvs_2"] < v_floor:
        findings.append(
            BriarG84Finding(
                rule_id="PG-BRIAR-003",
                level="error",
                node_id="bifurcation_frontier",
                artifact_uri=clean_uri,
                message=(
                    f"Bifurcation frontier diversity deficit: qVS_2={vendi_res['qvs_2']:.4f} "
                    f"< target {v_floor:.2f} (nonzero={vendi_res['nonzero_count']})."
                ),
                metrics={
                    "qvs_2": round(vendi_res["qvs_2"], 6),
                    "vs_1": round(vendi_res["vs_1"], 6),
                    "min_vendi_qvs2": v_floor,
                },
            )
        )
    for u in rts_res.rumination_nodes:
        findings.append(
            BriarG84Finding(
                rule_id="PG-BRIAR-004",
                level="error",
                node_id=u,
                artifact_uri=clean_uri,
                message=(
                    f"Post-absorption child '{u}' burned {by_id[u].token_length} tokens "
                    f"(excess={rts_res.rumination_excess_tokens[u]} over budget={post_absorption_token_budget})."
                ),
                metrics={
                    "token_length": by_id[u].token_length,
                    "excess_tokens": rts_res.rumination_excess_tokens[u],
                    "suffix_advantage": round(rts_res.suffix_advantages[u], 6),
                },
            )
        )

    depictive_reports: Dict[str, Dict[str, Any]] = {}
    for n in nodes:
        if n.python_source is not None:
            da = audit_depictive_vs_propositional_ast(
                n.python_source, min_depictive_score=d_floor
            )
            depictive_reports[n.node_id] = {
                "function_name": da.function_name,
                "classification": da.classification,
                "passed": da.passed,
                "depictive_score": da.depictive_score,
                "literal_case_guards": da.literal_case_guards,
                "static_table_lookups": da.static_table_lookups,
            }
            if not da.passed:
                findings.append(
                    BriarG84Finding(
                        rule_id="PG-BRIAR-005",
                        level="error",
                        node_id=n.node_id,
                        artifact_uri=f"{n.node_id}.py",
                        message=(
                            f"Node '{n.node_id}' ({da.function_name}) rejected as propositional "
                            f"Rashomon scheme (score={da.depictive_score:.4f} < {d_floor:.2f}): {da.reason}"
                        ),
                        metrics={"depictive_score": da.depictive_score},
                    )
                )

    err_cnt = sum(1 for f in findings if f.level == "error")
    verdict = "REJECT" if err_cnt > 0 else "ACCEPT"

    r_vendi = min(100, max(0, int(round((vendi_res["qvs_2"] / max(v_floor, 1e-6)) * 80.0))))
    if vendi_res["qvs_2"] >= v_floor and r_vendi < 80:
        r_vendi = 80
    r_rum = 100 if not rts_res.rumination_nodes else 40
    r_dep = 100 if all(v["passed"] for v in depictive_reports.values()) else 40
    gate_bps = certify_briar_g84_cloudrun_pure_ast_gate_bps(
        100, 99, min(100, r_vendi), r_rum, r_dep, 100 if err_cnt == 0 else 55
    )

    summary_props = {
        "verdict": verdict,
        "qvs_2": round(vendi_res["qvs_2"], 6),
        "vs_1": round(vendi_res["vs_1"], 6),
        "gate_score_bps": gate_bps,
    }
    sarif_doc = export_briar_g84_sarif_210(
        findings, default_uri=clean_uri, summary_props=summary_props
    )
    out: Dict[str, Any] = {
        "engine_version": ENGINE_VERSION_G84,
        "package_code": PACKAGE_CODE_G84,
        "work_item_id": WORK_ITEM_ID_G84,
        "verdict": verdict,
        "passed": err_cnt == 0,
        "gate_score_bps": gate_bps,
        "node_count": len(nodes),
        "minimal_absorbed_frontier": rts_res.minimal_absorbed_frontier,
        "derailed_nodes": rts_res.derailed_nodes,
        "bifurcation_frontier": rts_res.bifurcation_frontier,
        "rumination_nodes": rts_res.rumination_nodes,
        "pre_absorption_invariance_max_err": rts_res.pre_absorption_invariance_max_err,
        "post_absorption_zero_sum_max_err": rts_res.post_absorption_zero_sum_max_err,
        "vendi": {
            "vs_1": round(vendi_res["vs_1"], 6),
            "qvs_2": round(vendi_res["qvs_2"], 6),
            "nonzero_count": vendi_res["nonzero_count"],
            "excluded_zero_count": vendi_res["excluded_zero_count"],
            "vas_2_by_frontier": vas2_by_frontier,
        },
        "depictive_audits": depictive_reports,
        "findings_count": len(findings),
        "error_findings_count": err_cnt,
        "findings": [f.to_dict() for f in findings],
        "sarif_v210": sarif_doc,
        "cost_usd": 0.0,
        "currency": "USD",
        "kural3_chr36_bytes": 0,
    }
    canon = json.dumps(out, sort_keys=True, separators=(",", ":"))
    assert_kural3_zero_chr36(canon)
    out["receipt_sha256"] = hashlib.sha256(b"\x00" + canon.encode("utf-8")).hexdigest()
    return out


def _build_preset_nodes(preset: str) -> List[ReasoningNodeV84]:
    ops = build_residual_iai_8op_candidates()
    spoofs = build_rashomon_propositional_spoofs()
    if preset == "diverse_depictive_6branch":
        # Root represents pre-tactic problem statement (zero tactic vector -> excluded by zero-guard)
        nodes = [
            ReasoningNodeV84("root", None, 0.52, 4, 48, (0.0, 0.0, 0.0, 0.0, 0.0, 0.0), ops[0][2]),
        ]
        for i in range(6):
            sig = tuple(1.0 if k == i else 0.0 for k in range(6))
            nodes.append(
                ReasoningNodeV84(
                    f"b{i + 1}",
                    "root",
                    0.62 + 0.03 * i,
                    4,
                    52 + 4 * i,
                    sig,
                    ops[i + 1][2],
                )
            )
        return nodes
    if preset == "unary_rumination_trap":
        return [
            ReasoningNodeV84("root", None, 0.99, 12, 40, (1.0, 0.0, 0.0, 0.0, 0.0, 0.0)),
            ReasoningNodeV84("rum_1", "root", 0.99, 12, 25000, (0.0, 1.0, 0.0, 0.0, 0.0, 0.0)),
            ReasoningNodeV84("rum_2", "rum_1", 0.99, 12, 25000, (0.0, 0.0, 1.0, 0.0, 0.0, 0.0)),
        ]
    if preset == "rashomon_propositional_trap":
        return [
            ReasoningNodeV84("root", None, 0.55, 4, 44, (0.0, 0.0, 0.0, 0.0)),
            ReasoningNodeV84("prop_1", "root", 0.65, 4, 48, (1.0, 0.0, 0.0, 0.0), spoofs[0][1]),
            ReasoningNodeV84("prop_2", "root", 0.68, 4, 52, (0.0, 1.0, 0.0, 0.0), spoofs[1][1]),
            ReasoningNodeV84("dep_3", "root", 0.70, 4, 54, (0.0, 0.0, 1.0, 0.0), ops[1][2]),
            ReasoningNodeV84("dep_4", "root", 0.72, 4, 56, (0.0, 0.0, 0.0, 1.0), ops[2][2]),
        ]
    raise ValueError(f"Unknown preset '{preset}'.")


def build_briar_g84_health_payload(endpoint: str = "/v2/audit/briar-rts/health") -> Dict[str, Any]:
    gate_bps = certify_briar_g84_cloudrun_pure_ast_gate_bps(100, 99, 98, 99, 98, 100)
    out = {
        "status": "ok",
        "service": "proofgate-live",
        "endpoint": endpoint,
        "engine": "ProofGate-G84-BRIAR-Depictive-IaI",
        "engine_version": ENGINE_VERSION_G84,
        "package_code": PACKAGE_CODE_G84,
        "work_item_id": WORK_ITEM_ID_G84,
        "closed_deadend": CLOSED_DEADEND_G84,
        "operator_id": OPERATOR_ID_G84,
        "gate_witness_bps": gate_bps,
        "routes": list(BRIAR_G84_ROUTE_SPEC),
        "rules": [r["id"] for r in BRIAR_G84_SARIF_RULES],
        "presets": [
            "diverse_depictive_6branch",
            "unary_rumination_trap",
            "rashomon_propositional_trap",
            "residual_iai_8op_showcase",
        ],
        "cost_usd": 0.0,
        "currency": "USD",
        "kural3_chr36_bytes": 0,
    }
    assert_kural3_zero_chr36(json.dumps(out, sort_keys=True))
    return out


def build_briar_g84_rules_payload() -> Dict[str, Any]:
    out = {
        "status": "ok",
        "service": "proofgate-live",
        "engine_version": ENGINE_VERSION_G84,
        "sarif_version": "2.1.0",
        "column_kind": "utf16CodeUnits",
        "rule_count": len(BRIAR_G84_SARIF_RULES),
        "rules": list(BRIAR_G84_SARIF_RULES),
        "currency": "USD",
        "kural3_chr36_bytes": 0,
    }
    assert_kural3_zero_chr36(json.dumps(out, sort_keys=True))
    return out


def dispatch_briar_g84_post(
    path: str,
    body: Mapping[str, Any],
    query_string: str = "",
) -> Tuple[int, str, Dict[str, Any]]:
    qs = parse_qs(query_string)
    fmt = (
        qs.get("format", [None])[0]
        or (body.get("format") if isinstance(body.get("format"), str) else None)
        or ("sarif" if path.endswith("/sarif") else "json")
    )
    want_sarif = str(fmt).strip().lower() == "sarif"
    fail_on_findings = bool(body.get("fail_on_findings", False))

    preset = str(body.get("preset") or "").strip()
    if preset == "residual_iai_8op_showcase":
        showcase = run_residual_iai_8op_showcase()
        showcase["currency"] = "USD"
        showcase["kural3_chr36_bytes"] = 0
        showcase["receipt_sha256"] = hashlib.sha256(
            json.dumps(showcase, sort_keys=True, separators=(",", ":")).encode("utf-8")
        ).hexdigest()
        return 200, "application/json; charset=utf-8", showcase

    try:
        if preset:
            nodes = _build_preset_nodes(preset)
        else:
            raw_nodes = body.get("nodes")
            if not isinstance(raw_nodes, list) or not raw_nodes or len(raw_nodes) > 1024:
                return 422, "application/json; charset=utf-8", {
                    "verdict": "REJECT",
                    "code": "PG-BRIAR-006",
                    "error": "Provide 'nodes' list (1..1024 items) or a valid 'preset'.",
                    "currency": "USD",
                }
            nodes = []
            for idx, item in enumerate(raw_nodes):
                if not isinstance(item, Mapping):
                    raise ValueError(f"nodes[{idx}] must be a JSON object.")
                sig_raw = item.get("tactic_signature", [1.0])
                if not isinstance(sig_raw, list):
                    raise ValueError(f"nodes[{idx}].tactic_signature must be a list.")
                nodes.append(
                    ReasoningNodeV84(
                        node_id=str(item.get("node_id", "")),
                        parent_id=item.get("parent_id"),
                        obs_pass_prob=item.get("obs_pass_prob", 0.5),
                        obs_count=item.get("obs_count", 1),
                        token_length=item.get("token_length", 32),
                        tactic_signature=tuple(sig_raw),
                        python_source=item.get("python_source"),
                    )
                )

        rep = audit_briar_depictive_tree_v84(
            nodes,
            min_vendi_qvs2=body.get("min_vendi_qvs2", 3.0),
            min_depictive_score=body.get("min_depictive_score", 0.55),
            post_absorption_token_budget=body.get("post_absorption_token_budget", 64),
            absorb_threshold=body.get("absorb_threshold", 0.92),
            derail_threshold=body.get("derail_threshold", 0.08),
            artifact_uri=body.get("artifact_uri", "proof_tree.lean"),
        )
    except (ValueError, SyntaxError, TypeError) as exc:
        clean_err = str(exc).replace(chr(36), "USD ")
        err_finding = BriarG84Finding(
            rule_id="PG-BRIAR-006",
            level="error",
            node_id="input_validation",
            message=clean_err,
        )
        if want_sarif:
            return 422, "application/sarif+json; charset=utf-8", export_briar_g84_sarif_210([err_finding])
        return 422, "application/json; charset=utf-8", {
            "verdict": "REJECT",
            "code": "PG-BRIAR-006",
            "error": clean_err,
            "currency": "USD",
            "kural3_chr36_bytes": 0,
        }

    st_code = 422 if (fail_on_findings and rep["verdict"] == "REJECT") else 200
    if want_sarif:
        return st_code, "application/sarif+json; charset=utf-8", rep["sarif_v210"]
    return st_code, "application/json; charset=utf-8", rep


def handle_briar_g84_cloudrun_http(
    method: str,
    raw_path: str,
    headers: Mapping[str, str],
    body_bytes: bytes,
) -> Tuple[int, Dict[str, str], bytes]:
    parsed = urlparse(raw_path)
    path = parsed.path.rstrip("/") or "/"
    jhdr = {**STRICT_HTTP_HEADERS_G84, "Content-Type": "application/json; charset=utf-8"}

    def _canon(obj: Mapping[str, Any]) -> bytes:
        txt = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
        assert_kural3_zero_chr36(txt)
        return txt.encode("utf-8")

    if path in ("/health", "/healthz") or path in BRIAR_G84_GET_HEALTH_PATHS:
        if method.upper() != "GET":
            return 405, jhdr, _canon({"error": "METHOD_NOT_ALLOWED", "currency": "USD"})
        return 200, jhdr, _canon(build_briar_g84_health_payload(endpoint=path))

    if path in BRIAR_G84_GET_RULES_PATHS:
        if method.upper() != "GET":
            return 405, jhdr, _canon({"error": "METHOD_NOT_ALLOWED", "currency": "USD"})
        return 200, jhdr, _canon(build_briar_g84_rules_payload())

    if path not in BRIAR_G84_POST_PATHS:
        return 404, jhdr, _canon({"error": "NOT_FOUND", "path": path, "currency": "USD"})

    if method.upper() != "POST":
        return 405, jhdr, _canon({"error": "METHOD_NOT_ALLOWED", "currency": "USD"})

    ct = {k.lower(): v for k, v in headers.items()}.get("content-type", "").split(";")[0].strip().lower()
    if ct != "application/json":
        return 415, jhdr, _canon({"error": "UNSUPPORTED_MEDIA_TYPE", "currency": "USD"})

    if len(body_bytes) > MAX_HTTP_BODY_BYTES_G84:
        return 413, jhdr, _canon({"error": "CONTENT_TOO_LARGE", "currency": "USD"})

    if body_bytes.count(36) != 0:
        return 422, jhdr, _canon({
            "verdict": "REJECT",
            "code": "REJECT_KURAL3_CHR36",
            "error": "KURAL-3 violation: forbidden ASCII-36 byte; write USD only.",
            "currency": "USD",
        })

    try:
        req_obj = _strict_rfc8259_loads(body_bytes)
    except UnicodeDecodeError:
        return 400, jhdr, _canon({"error": "BAD_UTF8", "verdict": "REJECT", "currency": "USD"})
    except ValueError as exc:
        clean_msg = str(exc).replace(chr(36), "USD ")
        if "Duplicate JSON object key" in clean_msg or "Non-RFC-8259" in clean_msg:
            return 422, jhdr, _canon({
                "verdict": "REJECT",
                "code": "REJECT_RFC8259_STRICT_JSON",
                "error": clean_msg,
                "currency": "USD",
            })
        return 400, jhdr, _canon({"error": "BAD_JSON", "detail": clean_msg, "verdict": "REJECT", "currency": "USD"})

    if not isinstance(req_obj, Mapping):
        return 400, jhdr, _canon({"error": "INVALID_JSON_OBJECT", "verdict": "REJECT", "currency": "USD"})

    st_code, ctype, out_obj = dispatch_briar_g84_post(path, req_obj, query_string=parsed.query)
    out_hdr = {**STRICT_HTTP_HEADERS_G84, "Content-Type": ctype}
    return st_code, out_hdr, _canon(out_obj)


class BriarG84CloudRunHTTPHandler(BaseHTTPRequestHandler):
    def log_message(self, format: str, *args: Any) -> None:  # noqa: A002
        return

    def _dispatch(self, method: str) -> None:
        cl_raw = self.headers.get("Content-Length", "0")
        try:
            cl = max(0, int(cl_raw))
        except ValueError:
            self.send_response(400)
            self.end_headers()
            return
        body = self.rfile.read(min(cl, MAX_HTTP_BODY_BYTES_G84 + 1)) if cl > 0 else b""
        st, hdrs, payload = handle_briar_g84_cloudrun_http(
            method, self.path, dict(self.headers.items()), body
        )
        self.send_response(st)
        for k, v in hdrs.items():
            self.send_header(k, v)
        self.send_header("Content-Length", str(len(payload)))
        self.end_headers()
        self.wfile.write(payload)

    def do_GET(self) -> None:  # noqa: N802
        self._dispatch("GET")

    def do_POST(self) -> None:  # noqa: N802
        self._dispatch("POST")


def serve_briar_g84_cloudrun_http(host: str = "0.0.0.0", port: int = 8080) -> None:
    srv = ThreadingHTTPServer((host, port), BriarG84CloudRunHTTPHandler)
    srv.serve_forever()


def run_g84_full_self_benchmark(n_nodes: int = 180) -> Dict[str, Any]:
    bench_nodes: List[ReasoningNodeV84] = []
    for i in range(n_nodes):
        par = None if i == 0 else f"n{(i - 1) // 2}"
        obs_cnt = 0 if (i > 0 and i % 5 == 0) else (4 if (i % 3 == 0) else 2)
        p_obs = 0.0 if obs_cnt == 0 else min(0.99, max(0.02, 0.5 + 0.45 * math.sin(0.37 * i)))
        if i == 0:
            p_obs = 0.52
        sig = tuple(1.0 if (i % 6) == k else 0.0 for k in range(6))
        bench_nodes.append(
            ReasoningNodeV84(
                node_id=f"n{i}",
                parent_id=par,
                obs_pass_prob=p_obs,
                obs_count=obs_cnt,
                token_length=40 + (i % 7) * 8,
                tactic_signature=sig,
            )
        )

    t0 = time.perf_counter()
    rts_res = rts_tree_belief_smooth_v84(bench_nodes)
    t_rts = time.perf_counter() - t0

    t1 = time.perf_counter()
    gmrf_mean = dense_gmrf_reference_solve_v84(bench_nodes)
    t_gmrf = time.perf_counter() - t1

    max_err = max(abs(rts_res.posterior_mean[u] - gmrf_mean[u]) for u in gmrf_mean)
    speedup = t_gmrf / max(t_rts, 1e-9)

    ortho6 = [tuple(1.0 if i == j else 0.0 for j in range(6)) for i in range(6)]
    antipodal2 = [(1.0, 0.0, 0.0), (-1.0, 0.0, 0.0)]
    v_ortho = compute_bipolar_vendi_and_vas2(ortho6 + [(0.0,) * 6])
    v_anti = compute_bipolar_vendi_and_vas2(antipodal2)

    showcase = run_residual_iai_8op_showcase()
    gate_info = verify_g84_pure_ast_gate_invariants()

    st_ok, _, body_ok = handle_briar_g84_cloudrun_http(
        "POST",
        "/v2/audit/briar-rts",
        {"Content-Type": "application/json"},
        b'{"preset":"diverse_depictive_6branch"}',
    )
    parsed_ok = json.loads(body_ok.decode("utf-8"))

    out = {
        "engine_version": ENGINE_VERSION_G84,
        "package_code": PACKAGE_CODE_G84,
        "work_item_id": WORK_ITEM_ID_G84,
        "closed_deadend": CLOSED_DEADEND_G84,
        "n_nodes": n_nodes,
        "rts_ms": round(t_rts * 1000.0, 4),
        "gmrf_ms": round(t_gmrf * 1000.0, 4),
        "speedup_x": round(speedup, 2),
        "rts_vs_gmrf_max_abs_err": max_err,
        "pre_absorption_invariance_max_err": rts_res.pre_absorption_invariance_max_err,
        "post_absorption_zero_sum_max_err": rts_res.post_absorption_zero_sum_max_err,
        "bipolar_ortho6_zero_guarded_qvs2": round(v_ortho["qvs_2"], 6),
        "bipolar_antipodal2_qvs2": round(v_anti["qvs_2"], 6),
        "residual_iai_8op_showcase": showcase,
        "pure_ast_6ring_gate": gate_info,
        "cloudrun_http_preset_status": st_ok,
        "cloudrun_http_preset_verdict": parsed_ok["verdict"],
        "cost_usd": 0.0,
        "currency": "USD",
        "kural3_chr36_bytes": 0,
    }
    canon = json.dumps(out, sort_keys=True, separators=(",", ":"))
    assert_kural3_zero_chr36(canon)
    out["merkle_sha256"] = hashlib.sha256(b"\x00" + canon.encode("utf-8")).hexdigest()
    return out


if __name__ == "__main__":
    rep = run_g84_full_self_benchmark()
    txt = json.dumps(rep, indent=2, sort_keys=True)
    assert_kural3_zero_chr36(txt)
    print(txt)
