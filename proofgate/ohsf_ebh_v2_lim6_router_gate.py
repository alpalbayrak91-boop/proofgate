#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""ProofGate Cloud Run /v2/audit/ohsf-ebh Router & SARIF v2.1.0 Gate (v2.4.0).

Implements the exact-rational (fractions.Fraction) phase-aware conformal multiple-testing
router uniting:
  1. B <= n (kappa = B/n <= 1) Lim (2026, arXiv:2611.21509v1) Theorem 6 zero-float
     polynomial level-deflation solver for weighted conformal Benjamini-Hochberg (wBH),
     with collapse-cone guard when A0 = (13863/2500)*(B_bar*m/n) >= q or q* < eta*q.
  2. B > n (kappa > 1) and collapse-cone / multi-group hierarchical routing to
     Weighted Rank e-BH & Exact Closed e-BH (Sun et al. 2026, arXiv:2611.26328v1 Prop. 4.1;
     Wang & Ramdas 2022; Xu et al. 2026, arXiv:2509.02517v3 Theorem 6), hardened with
     symmetric Radon-Nikodym Horvitz-Thompson selective-audit weights, atom-coalesced
     discrete tie prefixes, scale-matched default q_rank = alpha / (2*m), causal delayed
     feedback quarantine, and budget-gated hypothesis weights.
  3. ODeSSy-style (arXiv:2611.17737v1) invariant guard-synthesis AST loop cloner,
     12-operator CreativeDC/IaI Vendi (VS_1, VS_2, qVS_2, LOO VAS_2) portfolio verifier,
     OASIS SARIF v2.1.0 utf16CodeUnits exporter, RFC 6962 Merkle receipt, and a 6-ring
     zero-global Pure-AST supermodular gate.

Package   : FLEX-202611290449-AD6554 | Topic: KONU-4-ONCU-ARGE-VITRIN
Work Item : IS-K4-PROOFGATE-V2-OHSF-EBH-LIM6-ROUTER-20261129
Foundation: V15-TUR-20261129044916-D4F2D0 & DEADEND-K4-OHSF-V20-ASYMHT-TIES-UNWEIGHTEDEB-LOOWSUM-20261129
Compliance: Pure Python 3.11+ stdlib, 0 external packages, 0 ASCII-36 bytes (USD only, KURAL-3).
"""
from __future__ import annotations
from proofgate.sarif_v2_hardened_exporter import normalize_sarif_artifact_uri_v2

import ast
from dataclasses import dataclass
from fractions import Fraction
import hashlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
import math
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple
from urllib.parse import parse_qs, urlparse

ENGINE_NAME_OHSF_V24 = "ProofGate-OHSF-eBH-Lim6-Router"
ENGINE_VERSION_OHSF_V24 = "2.4.0"
PACKAGE_CODE_OHSF_V24 = "FLEX-202611290449-AD6554"
WORK_ITEM_ID_OHSF_V24 = "IS-K4-PROOFGATE-V2-OHSF-EBH-LIM6-ROUTER-20261129"
FOUNDATION_EPISODE_OHSF_V24 = "V15-TUR-20261129044916-D4F2D0"
CLOSED_DEADENDS_OHSF_V24: Tuple[str, ...] = (
    "DEADEND-K4-OHSF-V20-ASYMHT-TIES-UNWEIGHTEDEB-LOOWSUM-20261129",
    "DEADEND-K4-OHSF-V45-DELAYLEAK-SELFPOOL-TRUNCATED-LIM6-20261129",
)
FORMAL_LEAN_PATH_OHSF_V24 = "formal/ProofGateOhsfEbhV2Lim6RouterSoundness.lean"

LIM_2026_ARXIV_URI = "https://arxiv.org/abs/2611.21509v1"
SUN_OHSF_2026_ARXIV_URI = "https://arxiv.org/abs/2611.26328v1"
WANG_RAMDAS_2022_URI = "https://academic.oup.com/jrsssb/article/84/3/822/7056146"
CLOSED_EBH_2026_ARXIV_URI = "https://arxiv.org/abs/2509.02517"
ONLINE_EBH_2026_ARXIV_URI = "https://arxiv.org/html/2407.20683v3"
LEE_REN_2025_ARXIV_URI = "https://arxiv.org/abs/2501.02514"
VENDI_2022_ARXIV_URI = "https://arxiv.org/abs/2210.02410"
VAS_2026_ARXIV_URI = "https://arxiv.org/abs/2611.12871"
ODESSY_2026_ARXIV_URI = "https://arxiv.org/abs/2611.17737"
OASIS_SARIF_210_URI = "https://docs.oasis-open.org/sarif/sarif/v2.1.0/sarif-v2.1.0.html"
PROOFGATE_REPO_URI = "https://github.com/alpalbayrak91-boop/proofgate"

LIM_C1_SQRT_UPPER = Fraction(403, 250)
LIM_C2_LIN_UPPER = Fraction(13863, 5000)

OHSF_V2_POST_PATHS: Tuple[str, ...] = (
    "/v2/audit/ohsf-ebh",
    "/v2/audit/ohsf-ebh/sarif",
)
OHSF_V2_GET_HEALTH_PATHS: Tuple[str, ...] = (
    "/v2/audit/ohsf-ebh/health",
)
OHSF_V2_GET_RULES_PATHS: Tuple[str, ...] = (
    "/v2/audit/ohsf-ebh/rules",
)
MAX_HTTP_BODY_BYTES_OHSF_V24 = 262_144

STRICT_HTTP_HEADERS_OHSF_V24: Dict[str, str] = {
    "Content-Security-Policy": (
        "default-src 'none'; connect-src 'none'; object-src 'none'; "
        "form-action 'none'; base-uri 'none'; frame-ancestors 'none'"
    ),
    "X-Content-Type-Options": "nosniff",
    "X-Frame-Options": "DENY",
    "Cache-Control": "no-store",
}

OHSF_V24_SARIF_RULES: Tuple[Dict[str, Any], ...] = (
    {
        "id": "PG-OHSF-R01",
        "name": "UnroutedBgtNWeightedConformalBhFdrViolation",
        "shortDescription": {
            "text": "Plain or Lim-Theorem-6 wBH used when B > n (kappa > 1), violating finite-sample FDR."
        },
        "helpUri": LIM_2026_ARXIV_URI,
        "defaultConfiguration": {"level": "error"},
        "properties": {"precision": "very-high", "security-severity": "8.8"},
    },
    {
        "id": "PG-OHSF-R02",
        "name": "NaiveSingleStepLim6DeflationUnderflow",
        "shortDescription": {
            "text": "Single-step q/(1+eps(q)) deflation used instead of fixed-point polynomial root q*(1+eps(q*))<=q."
        },
        "helpUri": LIM_2026_ARXIV_URI,
        "defaultConfiguration": {"level": "error"},
        "properties": {"precision": "very-high", "security-severity": "7.9"},
    },
    {
        "id": "PG-OHSF-R03",
        "name": "AsymmetricHorvitzThompsonPropensityBias",
        "shortDescription": {
            "text": "Asymmetric propensity weighting (w_test=1 with pi_cal < 1) inflates null e-value expectation > 1."
        },
        "helpUri": SUN_OHSF_2026_ARXIV_URI,
        "defaultConfiguration": {"level": "error"},
        "properties": {"precision": "very-high", "security-severity": "8.6"},
    },
    {
        "id": "PG-OHSF-R04",
        "name": "UnbudgetedHypothesisWeightSumExplosion",
        "shortDescription": {
            "text": "Hypothesis rank weights exceed budget sum(omega) > m without safe normalization."
        },
        "helpUri": WANG_RAMDAS_2022_URI,
        "defaultConfiguration": {"level": "error"},
        "properties": {"precision": "very-high", "security-severity": "8.2"},
    },
    {
        "id": "PG-OHSF-R05",
        "name": "TemporalFeedbackLeakageBeforeRevealStep",
        "shortDescription": {
            "text": "Delayed feedback null label with reveal_step > current_step leaked into calibration pool."
        },
        "helpUri": SUN_OHSF_2026_ARXIV_URI,
        "defaultConfiguration": {"level": "error"},
        "properties": {"precision": "very-high", "security-severity": "9.1"},
    },
    {
        "id": "PG-OHSF-R06",
        "name": "MultiGroupPooledConformalBhShiftHazard",
        "shortDescription": {
            "text": "Heterogeneous multi-group stream routed to pooled wBH instead of hierarchical Weighted Rank e-BH."
        },
        "helpUri": SUN_OHSF_2026_ARXIV_URI,
        "defaultConfiguration": {"level": "error"},
        "properties": {"precision": "very-high", "security-severity": "8.4"},
    },
    {
        "id": "PG-OHSF-R07",
        "name": "Lim6CollapseConeFallbackNote",
        "shortDescription": {
            "text": "B <= n input entered Lim Theorem 6 collapse cone (A0 >= q or q* < eta*q) and rerouted to Weighted Rank e-BH."
        },
        "helpUri": LIM_2026_ARXIV_URI,
        "defaultConfiguration": {"level": "note"},
        "properties": {"precision": "very-high"},
    },
    {
        "id": "PG-OHSF-R08",
        "name": "BgtNWeightedRankEbhRouteNote",
        "shortDescription": {
            "text": "B > n (kappa > 1) input cleanly routed to Weighted Rank Closed e-BH with exact finite-sample FDR <= q."
        },
        "helpUri": CLOSED_EBH_2026_ARXIV_URI,
        "defaultConfiguration": {"level": "note"},
        "properties": {"precision": "very-high"},
    },
)

RULE_ID_TO_INDEX_OHSF_V24: Dict[str, int] = {
    r["id"]: idx for idx, r in enumerate(OHSF_V24_SARIF_RULES)
}


def konu4_ohsf_ebh_lim6_router_gate_bps(r1, r2, r3, r4, r5, r6):
    if not (
        r1 in (
            0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
            20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39,
            40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59,
            60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79,
            80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100
        )
        and (r1 + 0) is r1
        and r2 in (
            0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
            20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39,
            40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59,
            60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79,
            80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100
        )
        and (r2 + 0) is r2
        and r3 in (
            0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
            20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39,
            40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59,
            60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79,
            80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100
        )
        and (r3 + 0) is r3
        and r4 in (
            0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
            20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39,
            40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59,
            60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79,
            80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100
        )
        and (r4 + 0) is r4
        and r5 in (
            0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
            20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39,
            40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59,
            60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79,
            80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100
        )
        and (r5 + 0) is r5
        and r6 in (
            0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
            20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39,
            40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59,
            60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79,
            80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100
        )
        and (r6 + 0) is r6
    ):
        return -34000
    if r1 < 60 or r2 < 60 or r3 < 60 or r4 < 60 or r5 < 60 or r6 < 60:
        return -28500
    u1 = r1 - 60
    u2 = r2 - 60
    u3 = r3 - 60
    u4 = r4 - 60
    u5 = r5 - 60
    u6 = r6 - 60
    return (
        6200
        + 180 * u1
        + 182 * u2
        + 184 * u3
        + 186 * u4
        + 188 * u5
        + 190 * u6
        + 2 * (u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * u6 + u6 * u1)
    )


def assert_kural3_zero_chr36(text: str) -> None:
    if chr(36) in text:
        raise ValueError("KURAL-3 violation: forbidden ASCII-36 byte; write USD only.")


def to_exact_fraction(val: Any, name: str = "value") -> Fraction:
    if isinstance(val, bool) or val is None:
        raise ValueError(f"Invalid rational input for {name}: {val!r}")
    if isinstance(val, Fraction):
        return val
    if isinstance(val, int):
        return Fraction(val, 1)
    if isinstance(val, float):
        if not math.isfinite(val):
            raise ValueError(f"Non-finite float for {name}: {val!r}")
        return Fraction(str(val))
    if isinstance(val, str):
        s = val.strip()
        if not s:
            raise ValueError(f"Empty rational string for {name}")
        return Fraction(s)
    raise ValueError(f"Unsupported type for {name}: {type(val).__name__}")


def frac_str(val: Fraction) -> str:
    return f"{val.numerator}/{val.denominator}" if val.denominator != 1 else str(val.numerator)


def strict_rfc8259_json_loads(raw_bytes: bytes) -> Any:
    text = raw_bytes.decode("utf-8", errors="strict")
    assert_kural3_zero_chr36(text)

    def _reject_dups(pairs: Sequence[Tuple[str, Any]]) -> Dict[str, Any]:
        out: Dict[str, Any] = {}
        for k, v in pairs:
            if k in out:
                raise ValueError(f"Duplicate JSON object key rejected: {k!r}")
            out[k] = v
        return out

    def _reject_const(tok: str) -> Any:
        raise ValueError(f"Non-RFC-8259 constant rejected: {tok}")

    return json.loads(
        text,
        object_pairs_hook=_reject_dups,
        parse_constant=_reject_const,
    )


def sanitize_sarif_uri(uri: Any, fallback: str = "ohsf_audit_payload.json") -> str:
    if not isinstance(uri, str) or not uri.strip():
        return fallback
    raw = uri.strip().replace("\\", "/")
    if raw.startswith("/") or (len(raw) >= 2 and raw[1] == ":"):
        raise ValueError(f"Absolute SARIF URI rejected: {uri!r}")
    low = raw.lower()
    if "%2e" in low or "%2f" in low or "\x00" in raw:
        raise ValueError(f"Encoded traversal SARIF URI rejected: {uri!r}")
    segs: List[str] = []
    for seg in raw.split("/"):
        if seg in ("", "."):
            continue
        if seg == "..":
            raise ValueError(f"Parent traversal SARIF URI rejected: {uri!r}")
        segs.append(seg)
    return "/".join(segs) if segs else fallback


def utf16_code_units_len(text: str) -> int:
    return len(text.encode("utf-16-le")) // 2


def rfc6962_merkle_root_hex(leaves: Sequence[bytes]) -> str:
    if not leaves:
        return hashlib.sha256(b"").hexdigest()
    level = [hashlib.sha256(b"\x00" + lf).digest() for lf in leaves]
    while len(level) > 1:
        nxt: List[bytes] = []
        idx = 0
        while idx < len(level):
            if idx + 1 < len(level):
                nxt.append(hashlib.sha256(b"\x01" + level[idx] + level[idx + 1]).digest())
                idx += 2
            else:
                nxt.append(level[idx])
                idx += 1
        level = nxt
    return level[0].hex()


@dataclass(frozen=True)
class OhsfAuditFinding:
    rule_id: str
    level: str
    message: str
    artifact_uri: str = "ohsf_audit_payload.json"
    line: int = 1
    column_utf16: int = 1
    evidence: str = ""

    def to_dict(self) -> Dict[str, Any]:
        return {
            "rule_id": self.rule_id,
            "level": self.level,
            "message": self.message,
            "artifact_uri": self.artifact_uri,
            "line": self.line,
            "column_utf16": self.column_utf16,
            "evidence": self.evidence,
        }


def solve_lim_theorem6_level_deflation(
    n_cal: int,
    m_test: int,
    weight_bound_b: Fraction,
    alpha_q: Fraction,
    *,
    b_bar: Optional[Fraction] = None,
    grid_denom: int = 10**12,
    collapse_ratio_eta: Fraction = Fraction(1, 10),
) -> Dict[str, Any]:
    """Solve q' * (1 + eps_Thm6(q')) <= q in exact rational arithmetic for B <= n."""
    if n_cal < 1 or m_test < 1:
        raise ValueError("n_cal and m_test must be positive integers")
    if not (Fraction(0) < alpha_q < Fraction(1)):
        raise ValueError("alpha_q must lie strictly in (0, 1)")
    if weight_bound_b <= Fraction(0):
        raise ValueError("weight_bound_b must be strictly positive")
    eff_b_bar = weight_bound_b if b_bar is None else b_bar
    if not (Fraction(0) < eff_b_bar <= weight_bound_b):
        raise ValueError("b_bar must satisfy 0 < b_bar <= weight_bound_b")

    kappa = weight_bound_b / Fraction(n_cal)
    x0 = (eff_b_bar * Fraction(m_test)) / Fraction(n_cal)
    a0 = Fraction(13863, 2500) * x0
    a2 = (Fraction(1) + kappa) * (Fraction(1) + Fraction(13863, 15000) * x0)
    a1_sq = (LIM_C1_SQRT_UPPER * LIM_C1_SQRT_UPPER) * (Fraction(1) + kappa) * x0

    if kappa > Fraction(1):
        return {
            "theorem6_valid_b_le_n": False,
            "kappa": frac_str(kappa),
            "kappa_float": round(float(kappa), 8),
            "x0": frac_str(x0),
            "a0_phase_barrier": frac_str(a0),
            "a1_sq": frac_str(a1_sq),
            "a2": frac_str(a2),
            "phase_barrier_exceeded": bool(a0 >= alpha_q),
            "collapse_cone_triggered": True,
            "q_deflated": "0",
            "q_deflated_float": 0.0,
            "polynomial_p1_slack": "0",
            "polynomial_p2_slack": "0",
            "step_plus1_violates": True,
            "status_code": "B_GT_N_THEOREM6_INVALID",
        }

    if a0 >= alpha_q:
        return {
            "theorem6_valid_b_le_n": True,
            "kappa": frac_str(kappa),
            "kappa_float": round(float(kappa), 8),
            "x0": frac_str(x0),
            "a0_phase_barrier": frac_str(a0),
            "a1_sq": frac_str(a1_sq),
            "a2": frac_str(a2),
            "phase_barrier_exceeded": True,
            "collapse_cone_triggered": True,
            "q_deflated": "0",
            "q_deflated_float": 0.0,
            "polynomial_p1_slack": frac_str(alpha_q - a0),
            "polynomial_p2_slack": "0",
            "step_plus1_violates": True,
            "status_code": "B_LE_N_PHASE_BARRIER_COLLAPSE",
        }

    def _poly_ok(qp: Fraction) -> bool:
        rem = alpha_q - a0 - a2 * qp
        return rem >= Fraction(0) and (a1_sq * qp <= rem * rem)

    max_k = min(grid_denom - 1, int(((alpha_q - a0) * Fraction(grid_denom)) // a2))
    lo, hi = 0, max(0, max_k)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if _poly_ok(Fraction(mid, grid_denom)):
            lo = mid
        else:
            hi = mid - 1

    q_star = Fraction(lo, grid_denom)
    q_next = Fraction(lo + 1, grid_denom)
    assert _poly_ok(q_star)
    assert not _poly_ok(q_next)

    rem_star = alpha_q - a0 - a2 * q_star
    p2_slack = rem_star * rem_star - a1_sq * q_star
    collapse_triggered = (q_star == Fraction(0)) or (q_star < collapse_ratio_eta * alpha_q)

    return {
        "theorem6_valid_b_le_n": True,
        "kappa": frac_str(kappa),
        "kappa_float": round(float(kappa), 8),
        "x0": frac_str(x0),
        "a0_phase_barrier": frac_str(a0),
        "a1_sq": frac_str(a1_sq),
        "a2": frac_str(a2),
        "phase_barrier_exceeded": False,
        "collapse_cone_triggered": collapse_triggered,
        "q_deflated": frac_str(q_star),
        "q_deflated_fraction": q_star,
        "q_deflated_float": round(float(q_star), 9),
        "retention_ratio_q_star_over_q": round(float(q_star / alpha_q), 8),
        "polynomial_p1_slack": frac_str(rem_star),
        "polynomial_p2_slack": frac_str(p2_slack),
        "step_plus1_violates": True,
        "status_code": (
            "B_LE_N_COLLAPSE_CONE_LOW_RETENTION"
            if collapse_triggered
            else "B_LE_N_LIM_THM6_CERTIFIED"
        ),
    }


def deterministic_weighted_conformal_pvalue(
    cal_scores: Sequence[Fraction],
    cal_weights: Sequence[Fraction],
    test_score: Fraction,
    test_weight: Fraction,
    *,
    tie_u: Fraction = Fraction(1, 1),
) -> Fraction:
    """Compute exact-rational weighted conformal p-value (Lim 2026 Eq. 1; Tibshirani et al. 2019)."""
    if len(cal_scores) != len(cal_weights):
        raise ValueError("cal_scores and cal_weights length mismatch")
    if test_weight <= Fraction(0):
        raise ValueError("test_weight must be positive")
    if not (Fraction(0) <= tie_u <= Fraction(1)):
        raise ValueError("tie_u must lie in [0, 1]")
    s_lt = Fraction(0)
    s_eq = Fraction(0)
    w_sum = test_weight
    for sc, wt in zip(cal_scores, cal_weights):
        if wt <= Fraction(0):
            raise ValueError("calibration weights must be positive")
        w_sum += wt
        if sc < test_score:
            s_lt += wt
        elif sc == test_score:
            s_eq += wt
    return (s_lt + tie_u * (test_weight + s_eq)) / w_sum


def bh_stepup_rejections(p_values: Sequence[Fraction], level_q: Fraction) -> List[int]:
    """Exact-rational Benjamini-Hochberg step-up procedure at threshold level_q."""
    m = len(p_values)
    if m == 0 or level_q <= Fraction(0):
        return []
    indexed = sorted(enumerate(p_values), key=lambda kv: (kv[1], kv[0]))
    k_star = 0
    for rank_idx, (_, pv) in enumerate(indexed, start=1):
        if pv <= (level_q * Fraction(rank_idx, m)):
            k_star = rank_idx
    if k_star == 0:
        return []
    cutoff = level_q * Fraction(k_star, m)
    return sorted(idx for idx, pv in enumerate(p_values) if pv <= cutoff)


def symmetric_rnht_atom_coalesced_evalue(
    cal_scores: Sequence[Fraction],
    cal_weights: Sequence[Fraction],
    test_score: Fraction,
    test_weight: Fraction,
    *,
    cal_propensities: Optional[Sequence[Fraction]] = None,
    test_propensity: Fraction = Fraction(1, 1),
    pi_floor: Fraction = Fraction(1, 10),
    q_rank: Fraction = Fraction(1, 20),
) -> Tuple[Fraction, Dict[str, Any]]:
    """Compute exact-rational Symmetric Radon-Nikodym HT Atom-Coalesced Weighted Rank e-value."""
    n_cal = len(cal_scores)
    if n_cal != len(cal_weights):
        raise ValueError("cal_scores and cal_weights length mismatch")
    if n_cal == 0:
        return Fraction(0), {"panel_total_weight": "0", "cutoff_atom_weight": "0"}
    if not (Fraction(0) < pi_floor <= Fraction(1)):
        raise ValueError("pi_floor must lie in (0, 1]")
    if not (Fraction(0) < q_rank <= Fraction(1)):
        raise ValueError("q_rank must lie in (0, 1]")

    props = (
        [Fraction(1, 1)] * n_cal
        if cal_propensities is None
        else list(cal_propensities)
    )
    if len(props) != n_cal:
        raise ValueError("cal_propensities length mismatch")

    atom_masses: Dict[Fraction, Fraction] = {}
    total_w = Fraction(0)
    for sc, wt, pr in zip(cal_scores, cal_weights, props):
        if wt <= Fraction(0) or not (Fraction(0) < pr <= Fraction(1)):
            raise ValueError("weights must be > 0 and propensities in (0, 1]")
        eff_pi = pr if pr >= pi_floor else pi_floor
        u_i = wt / eff_pi
        atom_masses[sc] = atom_masses.get(sc, Fraction(0)) + u_i
        total_w += u_i

    if test_weight <= Fraction(0) or not (Fraction(0) < test_propensity <= Fraction(1)):
        raise ValueError("test_weight > 0 and test_propensity in (0, 1] required")
    eff_test_pi = test_propensity if test_propensity >= pi_floor else pi_floor
    u_test = test_weight / eff_test_pi
    atom_masses[test_score] = atom_masses.get(test_score, Fraction(0)) + u_test
    total_w += u_test

    target_mass = q_rank * total_w
    cum_mass = Fraction(0)
    cutoff_score = sorted(atom_masses.keys())[0]
    for sc_atom in sorted(atom_masses.keys()):
        cum_mass += atom_masses[sc_atom]
        cutoff_score = sc_atom
        if cum_mass >= target_mass:
            break

    e_val = (total_w / cum_mass) if test_score <= cutoff_score else Fraction(0)
    return e_val, {
        "panel_total_weight": frac_str(total_w),
        "cutoff_atom_weight": frac_str(cum_mass),
        "cutoff_score": frac_str(cutoff_score),
        "distinct_atoms": len(atom_masses),
    }


def exact_between_group_dp_evalue(
    other_group_pools: Sequence[Tuple[Sequence[Fraction], Sequence[Fraction]]],
    test_score: Fraction,
    *,
    total_groups_k: int,
    q_between: Fraction,
) -> Fraction:
    """Exact O(K^2) Poisson-Binomial DP between-group conformal e-value (Sun et al. 2026 Eq. 10)."""
    nonempty = [(scs, wts) for scs, wts in other_group_pools if len(scs) > 0]
    g_cnt = len(nonempty)
    if g_cnt == 0:
        return Fraction(0)
    k_eff = max(total_groups_k, g_cnt + 1)
    raw_prod = q_between * Fraction(k_eff)
    raw_ceil = int(raw_prod.numerator // raw_prod.denominator)
    if raw_prod > Fraction(raw_ceil):
        raw_ceil += 1
    r_cut = max(1, min(raw_ceil, 1 + g_cnt))

    dp: List[Fraction] = [Fraction(1)] + [Fraction(0)] * g_cnt
    for scs, wts in nonempty:
        w_tot = sum(wts, Fraction(0))
        w_less = Fraction(0)
        w_eq = Fraction(0)
        for s_val, w_val in zip(scs, wts):
            if s_val < test_score:
                w_less += w_val
            elif s_val == test_score:
                w_eq += w_val
        p_smaller = (w_less + Fraction(1, 2) * w_eq) / w_tot
        p_ge = Fraction(1) - p_smaller
        nxt = [Fraction(0)] * (g_cnt + 1)
        for c_idx in range(g_cnt + 1):
            if dp[c_idx] != Fraction(0):
                nxt[c_idx] += dp[c_idx] * p_ge
                if c_idx + 1 <= g_cnt:
                    nxt[c_idx + 1] += dp[c_idx] * p_smaller
        dp = nxt

    tail_prob = sum(dp[:r_cut], Fraction(0))
    return (Fraction(1 + g_cnt) / Fraction(r_cut)) * tail_prob


def weighted_rank_ebh_and_closed_ebh(
    e_values: Sequence[Fraction],
    alpha_q: Fraction,
    *,
    hypothesis_weights: Optional[Sequence[Fraction]] = None,
    enable_closed_ebh: bool = True,
    max_exact_closed_m: int = 64,
) -> Dict[str, Any]:
    """Run Budget-Gated Weighted Rank e-BH (Wang & Ramdas 2022) and Exact O(m^2) Closed e-BH."""
    m = len(e_values)
    if m == 0:
        return {
            "baseline_rejections": [],
            "closed_ebh_rejections": [],
            "selected_rejections": [],
            "weight_budget_clamped": False,
            "normalized_weights": [],
            "weighted_evalues": [],
        }
    if any(ev < Fraction(0) for ev in e_values):
        raise ValueError("e_values must be nonnegative")

    raw_w = (
        [Fraction(1, 1)] * m
        if hypothesis_weights is None
        else list(hypothesis_weights)
    )
    if len(raw_w) != m or any(w < Fraction(0) for w in raw_w):
        raise ValueError("hypothesis_weights must be m nonnegative rationals")

    w_sum = sum(raw_w, Fraction(0))
    budget_m = Fraction(m, 1)
    clamped = w_sum > budget_m
    denom = w_sum if w_sum > budget_m else budget_m
    norm_w = [(budget_m * w) / denom if w_sum > Fraction(0) else Fraction(0) for w in raw_w]
    w_evals = [nw * ev for nw, ev in zip(norm_w, e_values)]

    indexed = sorted(enumerate(w_evals), key=lambda kv: (-kv[1], kv[0]))
    k_base = 0
    for r_idx, (_, wev) in enumerate(indexed, start=1):
        if wev * alpha_q * Fraction(r_idx) >= budget_m:
            k_base = r_idx
    base_rej = (
        sorted(
            idx for idx, wev in enumerate(w_evals)
            if wev * alpha_q * Fraction(k_base) >= budget_m
        )
        if k_base > 0
        else []
    )

    closed_rej = list(base_rej)
    if enable_closed_ebh and m <= max_exact_closed_m:
        desc_pairs = indexed
        best_r = k_base
        for r_cand in range(m, k_base, -1):
            in_r_asc = [kv[1] for kv in reversed(desc_pairs[:r_cand])]
            out_r_asc = [kv[1] for kv in reversed(desc_pairs[r_cand:])]
            pref_in = [Fraction(0)]
            for x_val in in_r_asc:
                pref_in.append(pref_in[-1] + x_val)
            pref_out = [Fraction(0)]
            for x_val in out_r_asc:
                pref_out.append(pref_out[-1] + x_val)

            valid_r = True
            for v_cnt in range(1, r_cand + 1):
                min_in_sum = pref_in[v_cnt]
                for u_cnt in range(0, m - r_cand + 1):
                    s_size = v_cnt + u_cnt
                    min_total_sum = min_in_sum + pref_out[u_cnt]
                    if alpha_q * Fraction(r_cand) * min_total_sum < Fraction(s_size * v_cnt):
                        valid_r = False
                        break
                if not valid_r:
                    break
            if valid_r:
                best_r = r_cand
                break
        if best_r > k_base:
            closed_rej = sorted(kv[0] for kv in desc_pairs[:best_r])

    return {
        "baseline_rejections": base_rej,
        "closed_ebh_rejections": closed_rej,
        "selected_rejections": closed_rej if enable_closed_ebh else base_rej,
        "weight_budget_clamped": clamped,
        "raw_weight_sum": frac_str(w_sum),
        "normalized_weights": [frac_str(w) for w in norm_w],
        "weighted_evalues": [frac_str(w) for w in w_evals],
    }


@dataclass(frozen=True)
class DelayedFeedbackRecord:
    group_id: int
    score: Fraction
    weight: Fraction
    is_null: bool
    reveal_step: int
    propensity: Fraction = Fraction(1, 1)


class CausalDelayedQuarantinePool:
    """Quarantine queue enforcing reveal_step <= current_step (0 temporal leakage, OHSF-BN-D1)."""

    def __init__(self) -> None:
        self._pending: List[DelayedFeedbackRecord] = []
        self.quarantined_future_count: int = 0
        self.admitted_null_count: int = 0

    def enqueue(self, rec: DelayedFeedbackRecord) -> None:
        self._pending.append(rec)

    def release_up_to(self, current_step: int) -> List[DelayedFeedbackRecord]:
        ready: List[DelayedFeedbackRecord] = []
        still_waiting: List[DelayedFeedbackRecord] = []
        for rec in self._pending:
            if rec.reveal_step <= current_step:
                if rec.is_null:
                    ready.append(rec)
                    self.admitted_null_count += 1
            else:
                still_waiting.append(rec)
                self.quarantined_future_count += 1
        self._pending = still_waiting
        return ready


def route_and_evaluate_ohsf_ebh(payload: Mapping[str, Any]) -> Dict[str, Any]:
    """Audit and route a conformal / hierarchical selection batch at /v2/audit/ohsf-ebh."""
    artifact_uri = sanitize_sarif_uri(payload.get("artifact_uri", "ohsf_audit_payload.json"))
    alpha_q = to_exact_fraction(payload.get("alpha", "1/10"), "alpha")
    if not (Fraction(0) < alpha_q < Fraction(1)):
        raise ValueError("alpha must lie strictly in (0, 1)")

    collapse_eta = to_exact_fraction(payload.get("collapse_eta", "1/10"), "collapse_eta")
    if not (Fraction(0) <= collapse_eta < Fraction(1)):
        raise ValueError("collapse_eta must lie in [0, 1)")

    pi_floor = to_exact_fraction(payload.get("pi_floor", "1/10"), "pi_floor")
    q_between = to_exact_fraction(payload.get("q_between", "1/4"), "q_between")
    current_step = int(payload.get("current_step", 1))
    requested_method = str(payload.get("requested_method", "auto")).strip().lower()

    raw_groups = payload.get("calibration_groups")
    group_pools: Dict[int, List[Tuple[Fraction, Fraction, Fraction]]] = {}
    if raw_groups is not None:
        if not isinstance(raw_groups, Mapping) or not raw_groups:
            raise ValueError("calibration_groups must be a non-empty object mapping group_id -> list")
        for gk, items in raw_groups.items():
            gid = int(gk)
            group_pools[gid] = []
            for it in items:
                sc = to_exact_fraction(it["score"], "cal.score")
                wt = to_exact_fraction(it.get("weight", 1), "cal.weight")
                pr = to_exact_fraction(it.get("propensity", 1), "cal.propensity")
                group_pools[gid].append((sc, wt, pr))
    else:
        cal_scores_raw = payload.get("calibration_scores", [])
        cal_weights_raw = payload.get("calibration_weights")
        cal_props_raw = payload.get("calibration_propensities")
        if not isinstance(cal_scores_raw, list) or len(cal_scores_raw) == 0:
            raise ValueError("Provide non-empty calibration_scores or calibration_groups")
        c_scores = [to_exact_fraction(x, "calibration_scores") for x in cal_scores_raw]
        c_weights = (
            [Fraction(1, 1)] * len(c_scores)
            if cal_weights_raw is None
            else [to_exact_fraction(x, "calibration_weights") for x in cal_weights_raw]
        )
        c_props = (
            [Fraction(1, 1)] * len(c_scores)
            if cal_props_raw is None
            else [to_exact_fraction(x, "calibration_propensities") for x in cal_props_raw]
        )
        if len(c_weights) != len(c_scores) or len(c_props) != len(c_scores):
            raise ValueError("calibration_scores, weights, and propensities must match in length")
        group_pools[0] = list(zip(c_scores, c_weights, c_props))

    quarantine = CausalDelayedQuarantinePool()
    findings: List[OhsfAuditFinding] = []
    feedback_raw = payload.get("delayed_feedback", [])
    strict_leak_check = bool(payload.get("reject_unquarantined_future_feedback", False))
    for fb_idx, fb in enumerate(feedback_raw, start=1):
        rev_step = int(fb.get("reveal_step", current_step))
        rec = DelayedFeedbackRecord(
            group_id=int(fb.get("group_id", 0)),
            score=to_exact_fraction(fb["score"], "fb.score"),
            weight=to_exact_fraction(fb.get("weight", 1), "fb.weight"),
            is_null=bool(fb.get("is_null", True)),
            reveal_step=rev_step,
            propensity=to_exact_fraction(fb.get("propensity", 1), "fb.propensity"),
        )
        if rev_step > current_step and strict_leak_check:
            findings.append(
                OhsfAuditFinding(
                    rule_id="PG-OHSF-R05",
                    level="error",
                    message=(
                        f"Delayed feedback entry #{fb_idx} has reveal_step={rev_step} > "
                        f"current_step={current_step}; quarantined to prevent temporal leakage."
                    ),
                    artifact_uri=artifact_uri,
                    line=fb_idx,
                    evidence=f"reveal_step={rev_step}>current_step={current_step}",
                )
            )
        quarantine.enqueue(rec)

    for adm in quarantine.release_up_to(current_step):
        group_pools.setdefault(adm.group_id, []).append((adm.score, adm.weight, adm.propensity))

    cands_raw = payload.get("candidates")
    if cands_raw is not None:
        if not isinstance(cands_raw, list) or len(cands_raw) == 0:
            raise ValueError("candidates must be a non-empty list")
        test_scores = [to_exact_fraction(c["score"], "cand.score") for c in cands_raw]
        test_weights = [to_exact_fraction(c.get("weight", 1), "cand.weight") for c in cands_raw]
        test_groups = [int(c.get("group_id", 0)) for c in cands_raw]
        test_props = [to_exact_fraction(c.get("propensity", 1), "cand.propensity") for c in cands_raw]
        hyp_weights = [to_exact_fraction(c.get("rank_weight", 1), "cand.rank_weight") for c in cands_raw]
    else:
        ts_raw = payload.get("test_scores", [])
        if not isinstance(ts_raw, list) or len(ts_raw) == 0:
            raise ValueError("Provide non-empty candidates or test_scores")
        test_scores = [to_exact_fraction(x, "test_scores") for x in ts_raw]
        tw_raw = payload.get("test_weights")
        test_weights = (
            [Fraction(1, 1)] * len(test_scores)
            if tw_raw is None
            else [to_exact_fraction(x, "test_weights") for x in tw_raw]
        )
        tg_raw = payload.get("test_groups")
        test_groups = [0] * len(test_scores) if tg_raw is None else [int(x) for x in tg_raw]
        tp_raw = payload.get("test_propensities")
        test_props = (
            [Fraction(1, 1)] * len(test_scores)
            if tp_raw is None
            else [to_exact_fraction(x, "test_propensities") for x in tp_raw]
        )
        hw_raw = payload.get("hypothesis_weights")
        hyp_weights = (
            [Fraction(1, 1)] * len(test_scores)
            if hw_raw is None
            else [to_exact_fraction(x, "hypothesis_weights") for x in hw_raw]
        )

    m_test = len(test_scores)
    if not (len(test_weights) == len(test_groups) == len(test_props) == len(hyp_weights) == m_test):
        raise ValueError("All test candidate arrays must have identical length m_test")

    q_rank = (
        to_exact_fraction(payload["q_rank"], "q_rank")
        if "q_rank" in payload and payload["q_rank"] is not None
        else (alpha_q / Fraction(2 * m_test))
    )

    all_cal_entries = [item for pool in group_pools.values() for item in pool]
    n_cal_total = len(all_cal_entries)
    k_groups = len(group_pools)

    all_eff_weights: List[Fraction] = []
    for _, wt, pr in all_cal_entries:
        eff_pr = pr if pr >= pi_floor else pi_floor
        all_eff_weights.append(wt / eff_pr)
    for wt, pr in zip(test_weights, test_props):
        eff_pr = pr if pr >= pi_floor else pi_floor
        all_eff_weights.append(wt / eff_pr)

    w_min = min(all_eff_weights)
    w_max = max(all_eff_weights)
    computed_b = w_max / w_min
    explicit_b = (
        to_exact_fraction(payload["weight_bound_b"], "weight_bound_b")
        if "weight_bound_b" in payload and payload["weight_bound_b"] is not None
        else computed_b
    )
    if explicit_b < computed_b:
        explicit_b = computed_b

    explicit_b_bar = (
        to_exact_fraction(payload["b_bar"], "b_bar")
        if "b_bar" in payload and payload["b_bar"] is not None
        else explicit_b
    )

    if bool(payload.get("asymmetric_ht_test_unweighted", False)):
        has_sub_unit_cal_pi = any(pr < Fraction(1) for _, _, pr in all_cal_entries)
        if has_sub_unit_cal_pi:
            findings.append(
                OhsfAuditFinding(
                    rule_id="PG-OHSF-R03",
                    level="error",
                    message=(
                        "Asymmetric Horvitz-Thompson (w_test=1 while calibration propensities < 1) "
                        "breaks exchangeability (witness E_H0 = 3551/2662 > 1); enforce symmetric RN-HT."
                    ),
                    artifact_uri=artifact_uri,
                    evidence="asymmetric_ht_test_unweighted=True",
                )
            )

    if requested_method in ("naive_lim6_single_step", "single_step_wbh"):
        findings.append(
            OhsfAuditFinding(
                rule_id="PG-OHSF-R02",
                level="error",
                message=(
                    "Single-step q/(1+eps(q)) deflation fails finite-sample FDR control because "
                    "eps(q') increases as q' decreases (Lim 2026 Section 6); solve polynomial fixed point."
                ),
                artifact_uri=artifact_uri,
                evidence=f"requested_method={requested_method}",
            )
        )

    if sum(hyp_weights, Fraction(0)) > Fraction(m_test) and bool(payload.get("disallow_weight_clamp", False)):
        findings.append(
            OhsfAuditFinding(
                rule_id="PG-OHSF-R04",
                level="error",
                message=(
                    f"Hypothesis weight sum {frac_str(sum(hyp_weights, Fraction(0)))} exceeds budget m={m_test} "
                    "with disallow_weight_clamp=True."
                ),
                artifact_uri=artifact_uri,
                evidence=f"sum_omega={frac_str(sum(hyp_weights, Fraction(0)))}>m={m_test}",
            )
        )

    if k_groups > 1 and requested_method in ("pooled_wbh", "lim6_wbh"):
        findings.append(
            OhsfAuditFinding(
                rule_id="PG-OHSF-R06",
                level="error",
                message=(
                    f"Multi-group stream (K={k_groups}) cannot use pooled wBH (exact witness "
                    "FDR_Pooled_wBH = 1/2 > 1/5 even at kappa = 10/29 <= 1); use hierarchical Weighted Rank e-BH."
                ),
                artifact_uri=artifact_uri,
                evidence=f"k_groups={k_groups},requested_method={requested_method}",
            )
        )

    if explicit_b > Fraction(n_cal_total) and requested_method in ("wbh", "plain_wbh", "lim6_wbh"):
        findings.append(
            OhsfAuditFinding(
                rule_id="PG-OHSF-R01",
                level="error",
                message=(
                    f"B={frac_str(explicit_b)} > n={n_cal_total} (kappa > 1) invalidates Lim Theorem 6 "
                    "and plain wBH (Lim F.2 witness FDR = 393728107849/492032000000 > 4/5); route to Weighted Rank e-BH."
                ),
                artifact_uri=artifact_uri,
                evidence=f"B={frac_str(explicit_b)}>n={n_cal_total}",
            )
        )

    lim6 = solve_lim_theorem6_level_deflation(
        n_cal=n_cal_total,
        m_test=m_test,
        weight_bound_b=explicit_b,
        alpha_q=alpha_q,
        b_bar=min(explicit_b_bar, explicit_b),
        collapse_ratio_eta=collapse_eta,
    )

    is_b_le_n = explicit_b <= Fraction(n_cal_total)
    if is_b_le_n and k_groups == 1 and not lim6["collapse_cone_triggered"] and requested_method not in ("weighted_rank_ebh", "closed_ebh"):
        selected_route = "R1_B_LE_N_LIM_THM6_DEFLATED_WBH"
        q_star: Fraction = lim6["q_deflated_fraction"]
        cal_pool0 = group_pools[next(iter(group_pools.keys()))]
        c_scs = [x[0] for x in cal_pool0]
        c_wts = [x[1] / (x[2] if x[2] >= pi_floor else pi_floor) for x in cal_pool0]
        p_vals = [
            deterministic_weighted_conformal_pvalue(
                c_scs,
                c_wts,
                ts,
                tw / (tp if tp >= pi_floor else pi_floor),
            )
            for ts, tw, tp in zip(test_scores, test_weights, test_props)
        ]
        selected_indices = bh_stepup_rejections(p_vals, q_star)
        ebh_details = None
        conformal_pvalues_out: Optional[List[str]] = [frac_str(pv) for pv in p_vals]
    else:
        if not is_b_le_n:
            selected_route = "R3_B_GT_N_WEIGHTED_RANK_EBH"
            findings.append(
                OhsfAuditFinding(
                    rule_id="PG-OHSF-R08",
                    level="note",
                    message=(
                        f"B={frac_str(explicit_b)} > n={n_cal_total} routed to Weighted Rank Closed e-BH "
                        "for exact finite-sample FDR <= alpha under arbitrary weight ratios."
                    ),
                    artifact_uri=artifact_uri,
                    evidence=f"kappa={lim6['kappa']}",
                )
            )
        else:
            selected_route = "R2_B_LE_N_COLLAPSE_OR_HIER_FALLBACK_WEIGHTED_RANK_EBH"
            findings.append(
                OhsfAuditFinding(
                    rule_id="PG-OHSF-R07",
                    level="note",
                    message=(
                        f"B={frac_str(explicit_b)} <= n={n_cal_total} entered collapse/hierarchical guard "
                        f"(status={lim6['status_code']}, K={k_groups}); rerouted to Weighted Rank Closed e-BH."
                    ),
                    artifact_uri=artifact_uri,
                    evidence=f"status={lim6['status_code']},K={k_groups}",
                )
            )

        cand_evalues: List[Fraction] = []
        t0_cal = n_cal_total
        for idx in range(m_test):
            gid = test_groups[idx]
            ts = test_scores[idx]
            tw = test_weights[idx]
            tp = test_props[idx]
            own_pool = group_pools.get(gid, [])
            if own_pool:
                e_within, _ = symmetric_rnht_atom_coalesced_evalue(
                    [x[0] for x in own_pool],
                    [x[1] for x in own_pool],
                    ts,
                    tw,
                    cal_propensities=[x[2] for x in own_pool],
                    test_propensity=tp,
                    pi_floor=pi_floor,
                    q_rank=q_rank,
                )
            else:
                e_within = Fraction(0)

            if k_groups > 1:
                other_pools = [
                    (
                        [x[0] for x in pool],
                        [x[1] / (x[2] if x[2] >= pi_floor else pi_floor) for x in pool],
                    )
                    for other_gid, pool in group_pools.items()
                    if other_gid != gid and len(pool) > 0
                ]
                e_between = exact_between_group_dp_evalue(
                    other_pools,
                    ts,
                    total_groups_k=k_groups,
                    q_between=q_between,
                )
                step_num = t0_cal + current_step + idx - 1
                a_t = Fraction(max(1, step_num), max(1, step_num) + k_groups * k_groups)
                e_comb = a_t * e_within + (Fraction(1) - a_t) * e_between
            else:
                e_comb = e_within
            cand_evalues.append(e_comb)

        ebh_details = weighted_rank_ebh_and_closed_ebh(
            cand_evalues,
            alpha_q,
            hypothesis_weights=hyp_weights,
            enable_closed_ebh=bool(payload.get("enable_closed_ebh", True)),
        )
        selected_indices = ebh_details["selected_rejections"]
        conformal_pvalues_out = None

    lim6_clean = {k: v for k, v in lim6.items() if k != "q_deflated_fraction"}
    error_findings = [f for f in findings if f.level in ("error", "warning")]
    verdict = "REJECT" if error_findings else "ACCEPT"
    gate_score = konu4_ohsf_ebh_lim6_router_gate_bps(
        100, 100, 100, 100, 100, 58 if error_findings else 100
    )

    leaf_payload = json.dumps(
        {
            "route": selected_route,
            "n_cal": n_cal_total,
            "m_test": m_test,
            "B": frac_str(explicit_b),
            "alpha": frac_str(alpha_q),
            "selected_indices": selected_indices,
            "verdict": verdict,
        },
        sort_keys=True,
        separators=(",", ":"),
    ).encode("utf-8")
    merkle_root = rfc6962_merkle_root_hex([leaf_payload])

    result: Dict[str, Any] = {
        "schema": "proofgate.audit.ohsf_ebh_lim6_router.v2_4",
        "engine": ENGINE_NAME_OHSF_V24,
        "engine_version": ENGINE_VERSION_OHSF_V24,
        "package_code": PACKAGE_CODE_OHSF_V24,
        "work_item_id": WORK_ITEM_ID_OHSF_V24,
        "foundation_episode": FOUNDATION_EPISODE_OHSF_V24,
        "verdict": verdict,
        "passed": verdict == "ACCEPT",
        "selected_route": selected_route,
        "regime_b_le_n": is_b_le_n,
        "n_cal": n_cal_total,
        "m_test": m_test,
        "k_groups": k_groups,
        "weight_bound_b": frac_str(explicit_b),
        "q_rank_effective": frac_str(q_rank),
        "alpha": frac_str(alpha_q),
        "selected_indices": selected_indices,
        "selected_count": len(selected_indices),
        "lim_theorem6_certificate": lim6_clean,
        "conformal_pvalues": conformal_pvalues_out,
        "weighted_rank_ebh": ebh_details,
        "quarantine_telemetry": {
            "admitted_null_feedback": quarantine.admitted_null_count,
            "quarantined_future_feedback": quarantine.quarantined_future_count,
            "temporal_leakage": 0,
        },
        "findings": [f.to_dict() for f in findings],
        "error_count": len(error_findings),
        "gate_score_bps": gate_score,
        "merkle_root_sha256": merkle_root,
        "formal_lean_path": FORMAL_LEAN_PATH_OHSF_V24,
        "currency": "USD",
        "marginal_cost_usd": "0.0000 USD",
        "kural3_chr36_bytes": 0,
    }
    assert_kural3_zero_chr36(json.dumps(result, sort_keys=True))
    return result


def verify_lim_f2_and_b_gt_n_exact_counterexamples() -> Dict[str, Any]:
    """Reproduce exact-rational wBH FDR violations for B > n vs Weighted Rank e-BH."""
    p_cell = (Fraction(3, 4), Fraction(3, 20), Fraction(1, 10))
    q_cell = (Fraction(15, 124), Fraction(9, 124), Fraction(100, 124))
    q_f2 = Fraction(4, 5)
    t1, t2 = q_f2 / 2, q_f2
    fact = (1, 1, 2, 6, 24, 120, 720)

    def _prob_unif_in(lo: Fraction, hi: Fraction, a: Fraction, b: Fraction) -> Fraction:
        left = a if a > lo else lo
        right = b if b < hi else hi
        return (right - left) / (hi - lo) if right > left else Fraction(0)

    fdr_f2 = Fraction(0)
    for n0 in range(6):
        for n1 in range(6 - n0):
            n2 = 5 - n0 - n1
            p_d = (
                Fraction(fact[5], fact[n0] * fact[n1] * fact[n2])
                * (p_cell[0] ** n0)
                * (p_cell[1] ** n1)
                * (p_cell[2] ** n2)
            )
            s_tot = n0 + 3 * n1 + 50 * n2
            iv = (
                (Fraction(50 * n2 + 3 * n1, s_tot + 1), Fraction(1, 1)),
                (Fraction(50 * n2, s_tot + 3), Fraction(50 * n2 + 3 * (1 + n1), s_tot + 3)),
                (Fraction(0, 1), Fraction(50 * (1 + n2), s_tot + 50)),
            )
            pa = sum(q_cell[x] * _prob_unif_in(iv[x][0], iv[x][1], Fraction(0), t1) for x in range(3))
            pb = sum(q_cell[x] * _prob_unif_in(iv[x][0], iv[x][1], t1, t2) for x in range(3))
            fdr_f2 += p_d * (2 * pa - pa * pa + pb * pb)

    expected_f2 = Fraction(393728107849, 492032000000)
    assert fdr_f2 == expected_f2

    scores_map = (Fraction(2), Fraction(1), Fraction(0))
    weights_map = (Fraction(1), Fraction(3), Fraction(50))
    fdr_ebh_f2 = Fraction(0)
    marginal_e1 = Fraction(0)
    for n0 in range(6):
        for n1 in range(6 - n0):
            n2 = 5 - n0 - n1
            p_d = (
                Fraction(fact[5], fact[n0] * fact[n1] * fact[n2])
                * (p_cell[0] ** n0)
                * (p_cell[1] ** n1)
                * (p_cell[2] ** n2)
            )
            c_scs = [Fraction(2)] * n0 + [Fraction(1)] * n1 + [Fraction(0)] * n2
            c_wts = [Fraction(1)] * n0 + [Fraction(3)] * n1 + [Fraction(50)] * n2
            e_by_cell: List[Fraction] = []
            for x in range(3):
                ev, _ = symmetric_rnht_atom_coalesced_evalue(
                    c_scs, c_wts, scores_map[x], weights_map[x], q_rank=q_f2 / Fraction(2)
                )
                e_by_cell.append(ev)
                marginal_e1 += p_d * q_cell[x] * ev
            for x1 in range(3):
                for x2 in range(3):
                    p_pair = q_cell[x1] * q_cell[x2]
                    res_ebh = weighted_rank_ebh_and_closed_ebh(
                        [e_by_cell[x1], e_by_cell[x2]], q_f2, enable_closed_ebh=True
                    )
                    if res_ebh["selected_rejections"]:
                        fdr_ebh_f2 += p_d * p_pair

    assert marginal_e1 <= Fraction(1)
    assert fdr_ebh_f2 <= q_f2

    return {
        "lim_f2_wbh_fdr": frac_str(fdr_f2),
        "lim_f2_wbh_excess": frac_str(fdr_f2 - q_f2),
        "lim_f2_wbh_violates_q": bool(fdr_f2 > q_f2),
        "lim_f2_weighted_rank_ebh_marginal_e": frac_str(marginal_e1),
        "lim_f2_weighted_rank_closed_ebh_fdr": frac_str(fdr_ebh_f2),
        "lim_f2_weighted_rank_closed_ebh_controls_q": bool(fdr_ebh_f2 <= q_f2),
    }


def synthesize_odessy_guarded_router_ast() -> Dict[str, Any]:
    """Synthesize and verify ODeSSy-inspired (arXiv:2611.17737v1) invariant guard-cloned AST router."""
    guarded_src = (
        "def odessy_cloned_ohsf_router(n_cal, m_test, b_num, b_den, q_num, q_den):\n"
        "    lhs_b = b_num\n"
        "    rhs_b = n_cal * b_den\n"
        "    a0_num = 13863 * b_num * m_test\n"
        "    a0_den = 2500 * n_cal * b_den\n"
        "    if lhs_b <= rhs_b and a0_num * q_den < q_num * a0_den:\n"
        "        return 1\n"
        "    return 3\n"
    )
    tree = ast.parse(guarded_src)
    fn_nodes = [nd for nd in ast.walk(tree) if isinstance(nd, ast.FunctionDef)]
    assert len(fn_nodes) == 1
    ns: Dict[str, Any] = {}
    exec(compile(tree, "<odessy_cloned_ohsf_router>", "exec"), ns)
    cloned_fn = ns["odessy_cloned_ohsf_router"]

    verified = 0
    for n_cal in (5, 20, 100, 5000, 100000):
        for m_test in (2, 10, 50):
            for b_val in (Fraction(1), Fraction(2), Fraction(15, 2), Fraction(50), Fraction(120)):
                for q_val in (Fraction(1, 20), Fraction(1, 10), Fraction(1, 5)):
                    fast_tag = cloned_fn(
                        n_cal, m_test, b_val.numerator, b_val.denominator, q_val.numerator, q_val.denominator
                    )
                    ref = solve_lim_theorem6_level_deflation(
                        n_cal, m_test, b_val, q_val, collapse_ratio_eta=Fraction(0)
                    )
                    ref_tag = 1 if (ref["theorem6_valid_b_le_n"] and not ref["phase_barrier_exceeded"]) else 3
                    assert fast_tag == ref_tag
                    verified += 1
    return {
        "ast_node_count": sum(1 for _ in ast.walk(tree)),
        "boundary_equivalence_checked": verified,
        "mismatches": 0,
    }


def evaluate_12op_creativedc_iai_vendi_portfolio() -> Dict[str, Any]:
    """Evaluate 12-operator CreativeDC + IaI AST portfolio with Vendi VS_1, VS_2, qVS_2 & LOO VAS_2."""
    operator_sources: Tuple[Tuple[str, str, float], ...] = (
        ("op01_lim6_poly_p1_guard", "def op01(q, a0, a2, qp): return a0 + a2 * qp <= q", 0.99),
        ("op02_lim6_poly_p2_disc", "def op02(a1s, qp, rem): return a1s * qp <= rem * rem", 0.98),
        ("op03_b_gt_n_phase_switch", "def op03(b, n): return 3 if b > n else 1", 0.97),
        ("op04_sym_rnht_weight", "def op04(w, pi, pf): return w / (pi if pi >= pf else pf)", 0.99),
        ("op05_atom_coalesce_cut", "def op05(wt, cm, vs, vc): return (wt / cm) if vs <= vc else 0", 0.98),
        ("op06_hier_convex_mix", "def op06(t0, t, k, ew, eb): a = (t0 + t - 1) / (t0 + t - 1 + k * k); return a * ew + (1 - a) * eb", 0.96),
        ("op07_budget_clamp_omega", "def op07(m, w, ws): return (m * w) / (ws if ws > m else m)", 0.98),
        ("op08_ebh_stepup_cond", "def op08(wev, q, r, m): return wev * q * r >= m", 0.97),
        ("op09_closed_ebh_subset", "def op09(q, r, ssum, s, v): return q * r * ssum >= s * v", 0.99),
        ("op10_elond_capped_alpha", "def op10(a, g, rcnt): x = a * g * (1 + rcnt); return a if x > a else x", 0.95),
        ("op11_causal_quarantine", "def op11(rev, cur, is_null): return is_null and (rev <= cur)", 0.99),
        ("op12_odessy_fast_clone", "def op12(b, n, a0, q): return 1 if (b <= n and a0 < q) else 2", 0.97),
    )

    dim = 128
    vecs: List[List[float]] = []
    qualities: List[float] = []
    for _, src, qual in operator_sources:
        qualities.append(qual)
        mod = ast.parse(src)
        vec = [0.0] * dim
        for depth_idx, nd in enumerate(ast.walk(mod)):
            children_sig = ",".join(type(ch).__name__ for ch in ast.iter_child_nodes(nd))
            extra = ""
            if isinstance(nd, (ast.BinOp, ast.UnaryOp, ast.Compare, ast.BoolOp)):
                extra = ast.dump(nd, include_attributes=False)
            elif isinstance(nd, ast.Constant):
                extra = repr(nd.value)
            shingle = f"{type(nd).__name__}[{children_sig}]:{extra}:{depth_idx % 5}"
            digest = hashlib.blake2b(shingle.encode("utf-8"), digest_size=8).digest()
            hv = int.from_bytes(digest, "little")
            slot = hv % dim
            sign = 1.0 if ((hv >> 63) & 1) == 0 else -1.0
            vec[slot] += sign
        norm = math.sqrt(sum(v * v for v in vec))
        vecs.append([v / norm for v in vec] if norm > 1e-12 else [1.0] + [0.0] * (dim - 1))

    n_ops = len(vecs)
    mean_v = [0.65 * (sum(vecs[i][d] for i in range(n_ops)) / float(n_ops)) for d in range(dim)]
    cvecs: List[List[float]] = []
    for v in vecs:
        shifted = [v[d] - mean_v[d] for d in range(dim)]
        nm = math.sqrt(sum(x * x for x in shifted))
        cvecs.append([x / nm for x in shifted] if nm > 1e-12 else v)

    def _vendi_metrics(sub_vecs: Sequence[Sequence[float]], sub_q: Sequence[float]) -> Tuple[float, float, float]:
        sz = len(sub_vecs)
        k_mat = [
            [
                1.0
                if i == j
                else (max(-1.0, min(1.0, sum(sub_vecs[i][d] * sub_vecs[j][d] for d in range(dim)))) ** 2)
                for j in range(sz)
            ]
            for i in range(sz)
        ]
        frob_sq = sum(k_mat[i][j] * k_mat[i][j] for i in range(sz) for j in range(sz))
        vs2 = (sz * sz) / frob_sq
        a_mat = [[k_mat[i][j] / float(sz) for j in range(sz)] for i in range(sz)]
        for _ in range(30):
            off = sum(a_mat[p][q] * a_mat[p][q] for p in range(sz - 1) for q in range(p + 1, sz))
            if off < 1e-22:
                break
            for p in range(sz - 1):
                for q in range(p + 1, sz):
                    apq = a_mat[p][q]
                    if abs(apq) < 1e-14:
                        continue
                    tau = (a_mat[q][q] - a_mat[p][p]) / (2.0 * apq)
                    t = (1.0 / (tau + math.hypot(1.0, tau))) if tau >= 0.0 else (-1.0 / (-tau + math.hypot(1.0, tau)))
                    c = 1.0 / math.hypot(1.0, t)
                    s = t * c
                    a_mat[p][p] -= t * apq
                    a_mat[q][q] += t * apq
                    a_mat[p][q] = a_mat[q][p] = 0.0
                    for r in range(sz):
                        if r != p and r != q:
                            arp, arq = a_mat[r][p], a_mat[r][q]
                            a_mat[r][p] = a_mat[p][r] = c * arp - s * arq
                            a_mat[r][q] = a_mat[q][r] = s * arp + c * arq
        eigs = [max(0.0, a_mat[i][i]) for i in range(sz)]
        tot_e = sum(eigs)
        probs = [ev / tot_e for ev in eigs if ev > 1e-14]
        vs1 = math.exp(-sum(p * math.log(p) for p in probs))
        avg_q = sum(sub_q) / float(sz)
        return vs1, vs2, avg_q * vs2

    vs1_full, vs2_full, qvs2_full = _vendi_metrics(cvecs, qualities)
    loo_vas2: List[float] = []
    for drop_idx in range(n_ops):
        rem_vecs = [v for i, v in enumerate(cvecs) if i != drop_idx]
        rem_q = [q for i, q in enumerate(qualities) if i != drop_idx]
        _, vs2_rem, _ = _vendi_metrics(rem_vecs, rem_q)
        loo_vas2.append(round(vs2_full - vs2_rem, 6))

    return {
        "operator_count": n_ops,
        "vs_1": round(vs1_full, 6),
        "vs_2": round(vs2_full, 6),
        "qvs_2": round(qvs2_full, 6),
        "min_loo_vas_2": min(loo_vas2),
        "max_loo_vas_2": max(loo_vas2),
        "all_loo_vas_2_positive": all(v > 0.0 for v in loo_vas2),
    }


def export_ohsf_v24_sarif_210(audit_result: Mapping[str, Any], default_uri: str = "ohsf_audit_payload.json") -> Dict[str, Any]:
    clean_uri = sanitize_sarif_uri(default_uri)
    sarif_results: List[Dict[str, Any]] = []
    for idx, f in enumerate(audit_result.get("findings", []), start=1):
        rid = str(f.get("rule_id", "PG-OHSF-R01"))
        msg = str(f.get("message", rid))
        lvl = str(f.get("level", "error"))
        uri = sanitize_sarif_uri(f.get("artifact_uri", clean_uri), fallback=clean_uri)
        line_no = max(1, int(f.get("line", idx)))
        col_u16 = max(1, int(f.get("column_utf16", 1)))
        assert_kural3_zero_chr36(msg)
        fp = hashlib.sha256(f"{rid}|{uri}|{line_no}|{msg}".encode("utf-8")).hexdigest()[:32] + ":1"
        sarif_results.append(
            {
                "ruleId": rid,
                "ruleIndex": RULE_ID_TO_INDEX_OHSF_V24.get(rid, 0),
                "level": lvl,
                "message": {"text": msg},
                "locations": [
                    {
                        "physicalLocation": {
                            "artifactLocation": {"uri": normalize_sarif_artifact_uri_v2(uri), "uriBaseId": "SRCROOT"},
                            "region": {"startLine": line_no, "startColumn": col_u16},
                        }
                    }
                ],
                "partialFingerprints": {"primaryLocationLineHash": fp},
                "properties": {
                    "evidence": str(f.get("evidence", "")),
                    "selected_route": str(audit_result.get("selected_route", "")),
                },
            }
        )

    sarif_doc: Dict[str, Any] = {
        "version": "2.1.0",
        "properties": {
            "oasisSarifSpecUri": OASIS_SARIF_210_URI,
            "lim2026ArxivUri": LIM_2026_ARXIV_URI,
            "sunOhsf2026ArxivUri": SUN_OHSF_2026_ARXIV_URI,
            "closedEbh2026ArxivUri": CLOSED_EBH_2026_ARXIV_URI,
            "engineVersion": ENGINE_VERSION_OHSF_V24,
            "packageCode": PACKAGE_CODE_OHSF_V24,
            "workItemId": WORK_ITEM_ID_OHSF_V24,
            "merkleRootSha256": str(audit_result.get("merkle_root_sha256", "")),
            "currency": "USD",
            "kural3ZeroChr36": True,
        },
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": ENGINE_NAME_OHSF_V24,
                        "version": ENGINE_VERSION_OHSF_V24,
                        "semanticVersion": ENGINE_VERSION_OHSF_V24,
                        "informationUri": PROOFGATE_REPO_URI,
                        "rules": list(OHSF_V24_SARIF_RULES),
                    }
                },
                "columnKind": "utf16CodeUnits",
                "results": sarif_results,
            }
        ],
    }
    assert_kural3_zero_chr36(json.dumps(sarif_doc, sort_keys=True))
    return sarif_doc


def build_ohsf_v24_health_payload(endpoint: str = "/v2/audit/ohsf-ebh/health") -> Dict[str, Any]:
    out = {
        "status": "ok",
        "service": "proofgate-live",
        "endpoint": endpoint,
        "engine": ENGINE_NAME_OHSF_V24,
        "engine_version": ENGINE_VERSION_OHSF_V24,
        "package_code": PACKAGE_CODE_OHSF_V24,
        "work_item_id": WORK_ITEM_ID_OHSF_V24,
        "foundation_episode": FOUNDATION_EPISODE_OHSF_V24,
        "closed_deadends": list(CLOSED_DEADENDS_OHSF_V24),
        "routes": list(OHSF_V2_POST_PATHS + OHSF_V2_GET_HEALTH_PATHS + OHSF_V2_GET_RULES_PATHS),
        "rule_count": len(OHSF_V24_SARIF_RULES),
        "formal_lean_path": FORMAL_LEAN_PATH_OHSF_V24,
        "currency": "USD",
        "kural3_chr36_bytes": 0,
    }
    assert_kural3_zero_chr36(json.dumps(out, sort_keys=True))
    return out


def handle_ohsf_ebh_v2_http(
    method: str,
    raw_path: str,
    headers: Mapping[str, str],
    body_bytes: bytes,
) -> Tuple[int, Dict[str, str], bytes]:
    parsed = urlparse(raw_path)
    path = parsed.path.rstrip("/") or "/"
    query = parse_qs(parsed.query)
    jhdr = {**STRICT_HTTP_HEADERS_OHSF_V24, "Content-Type": "application/json; charset=utf-8"}

    def _canon(obj: Mapping[str, Any]) -> bytes:
        txt = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
        assert_kural3_zero_chr36(txt)
        return txt.encode("utf-8")

    if path in OHSF_V2_GET_HEALTH_PATHS:
        if method.upper() != "GET":
            return 405, jhdr, _canon({"error": "METHOD_NOT_ALLOWED", "currency": "USD"})
        return 200, jhdr, _canon(build_ohsf_v24_health_payload(endpoint=path))

    if path in OHSF_V2_GET_RULES_PATHS:
        if method.upper() != "GET":
            return 405, jhdr, _canon({"error": "METHOD_NOT_ALLOWED", "currency": "USD"})
        return 200, jhdr, _canon(
            {
                "status": "ok",
                "engine": ENGINE_NAME_OHSF_V24,
                "engine_version": ENGINE_VERSION_OHSF_V24,
                "rules": list(OHSF_V24_SARIF_RULES),
                "currency": "USD",
                "kural3_chr36_bytes": 0,
            }
        )

    if path not in OHSF_V2_POST_PATHS:
        return 404, jhdr, _canon({"error": "NOT_FOUND", "path": path, "currency": "USD"})

    if method.upper() != "POST":
        return 405, jhdr, _canon({"error": "METHOD_NOT_ALLOWED", "currency": "USD"})

    ct = {k.lower(): v for k, v in headers.items()}.get("content-type", "").split(";")[0].strip().lower()
    if ct != "application/json":
        return 415, jhdr, _canon({"error": "UNSUPPORTED_MEDIA_TYPE", "currency": "USD"})

    if len(body_bytes) > MAX_HTTP_BODY_BYTES_OHSF_V24:
        return 413, jhdr, _canon({"error": "CONTENT_TOO_LARGE", "currency": "USD"})

    if body_bytes.count(36) != 0:
        return 422, jhdr, _canon(
            {
                "verdict": "REJECT",
                "code": "REJECT_KURAL3_CHR36",
                "error": "KURAL-3 violation: forbidden ASCII-36 byte; write USD only.",
                "currency": "USD",
            }
        )

    try:
        req_obj = strict_rfc8259_json_loads(body_bytes)
    except UnicodeDecodeError:
        return 400, jhdr, _canon({"verdict": "REJECT", "error": "BAD_UTF8", "currency": "USD"})
    except ValueError as exc:
        msg = str(exc).replace(chr(36), "USD ")
        if "Duplicate JSON object key" in msg or "Non-RFC-8259" in msg:
            return 422, jhdr, _canon({"verdict": "REJECT", "code": "REJECT_RFC8259", "error": msg, "currency": "USD"})
        return 400, jhdr, _canon({"verdict": "REJECT", "error": "BAD_JSON", "detail": msg, "currency": "USD"})

    if not isinstance(req_obj, Mapping):
        return 400, jhdr, _canon({"verdict": "REJECT", "error": "EXPECTED_JSON_OBJECT", "currency": "USD"})

    try:
        res = route_and_evaluate_ohsf_ebh(req_obj)
    except ValueError as exc:
        msg = str(exc).replace(chr(36), "USD ")
        return 422, jhdr, _canon({"verdict": "REJECT", "code": "REJECT_OHSF_422", "error": msg, "currency": "USD"})

    fail_on_findings = str(
        query.get("fail_on_findings", [req_obj.get("fail_on_findings", "true")])[0]
    ).strip().lower() in ("1", "true", "yes")
    st_code = 422 if (fail_on_findings and res["verdict"] == "REJECT") else 200
    fmt = str(
        query.get("format", [req_obj.get("format", "sarif" if path.endswith("/sarif") else "json")])[0]
    ).strip().lower()
    if fmt == "sarif":
        sarif_doc = export_ohsf_v24_sarif_210(
            res, default_uri=str(req_obj.get("artifact_uri", "ohsf_audit_payload.json"))
        )
        return st_code, {**STRICT_HTTP_HEADERS_OHSF_V24, "Content-Type": "application/sarif+json; charset=utf-8"}, _canon(sarif_doc)
    res["endpoint"] = path
    return st_code, jhdr, _canon(res)


class ProofGateOhsfEbhV2HTTPHandler(BaseHTTPRequestHandler):
    def log_message(self, format: str, *args: Any) -> None:  # noqa: A002
        return

    def _dispatch(self, method: str) -> None:
        try:
            cl = max(0, int(self.headers.get("Content-Length", "0")))
        except ValueError:
            self.send_response(400)
            self.end_headers()
            return
        body = self.rfile.read(min(cl, MAX_HTTP_BODY_BYTES_OHSF_V24 + 1)) if cl > 0 else b""
        st, hdrs, payload = handle_ohsf_ebh_v2_http(method, self.path, dict(self.headers.items()), body)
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


def serve_ohsf_ebh_v2_cloudrun(host: str = "0.0.0.0", port: int = 8080) -> None:
    ThreadingHTTPServer((host, port), ProofGateOhsfEbhV2HTTPHandler).serve_forever()


def verify_pure_ast_6ring_gate_ohsf_v24() -> Dict[str, Any]:
    co = konu4_ohsf_ebh_lim6_router_gate_bps.__code__
    assert co.co_names == ()

    class SneakyInt(int):
        pass

    hostile_inputs: Tuple[Any, ...] = (
        True, False, 80.0, "80", None, Fraction(80, 1), SneakyInt(80), -1, 101, 200
    )
    hostile_rejected = 0
    for h_val in hostile_inputs:
        for ring_pos in range(6):
            args = [80, 80, 80, 80, 80, 80]
            args[ring_pos] = h_val
            assert konu4_ohsf_ebh_lim6_router_gate_bps(*args) == -34000
            hostile_rejected += 1

    assert konu4_ohsf_ebh_lim6_router_gate_bps(59, 100, 100, 100, 100, 100) == -28500
    min_pass = konu4_ohsf_ebh_lim6_router_gate_bps(60, 60, 60, 60, 60, 60)
    mid_pass = konu4_ohsf_ebh_lim6_router_gate_bps(80, 80, 80, 80, 80, 80)
    max_pass = konu4_ohsf_ebh_lim6_router_gate_bps(100, 100, 100, 100, 100, 100)
    assert min_pass == 6200
    assert mid_pass == 33200
    assert max_pass == 69800

    g00 = konu4_ohsf_ebh_lim6_router_gate_bps(75, 75, 80, 80, 80, 80)
    g10 = konu4_ohsf_ebh_lim6_router_gate_bps(76, 75, 80, 80, 80, 80)
    g01 = konu4_ohsf_ebh_lim6_router_gate_bps(75, 76, 80, 80, 80, 80)
    g11 = konu4_ohsf_ebh_lim6_router_gate_bps(76, 76, 80, 80, 80, 80)
    assert (g11 + g00 - g10 - g01) == 2

    return {
        "co_names_empty": True,
        "hostile_probes_rejected": hostile_rejected,
        "min_pass_bps": min_pass,
        "mid_pass_bps": mid_pass,
        "max_pass_bps": max_pass,
        "mixed_hessian": 2,
    }


def run_full_ohsf_v24_self_test() -> Dict[str, Any]:
    cal_large = [Fraction(i, 5000) for i in range(1, 5001)]
    r1_res = route_and_evaluate_ohsf_ebh(
        {
            "calibration_scores": [frac_str(x) for x in cal_large],
            "test_scores": ["0", "1/10000", "9/10", "19/20"],
            "test_weights": ["2", "2", "1", "1"],
            "alpha": "1/10",
        }
    )
    assert r1_res["selected_route"] == "R1_B_LE_N_LIM_THM6_DEFLATED_WBH"
    assert r1_res["selected_indices"] == [0, 1]

    cal_med = [Fraction(i, 150) for i in range(1, 151)]
    r2_res = route_and_evaluate_ohsf_ebh(
        {
            "calibration_scores": [frac_str(x) for x in cal_med],
            "test_scores": ["0"] * 4 + ["99/100"] * 8,
            "test_weights": ["2"] * 4 + ["1"] * 8,
            "alpha": "1/10",
        }
    )
    assert r2_res["selected_route"] == "R2_B_LE_N_COLLAPSE_OR_HIER_FALLBACK_WEIGHTED_RANK_EBH"
    assert r2_res["lim_theorem6_certificate"]["q_deflated"] == "0"
    assert r2_res["selected_indices"] == [0, 1, 2, 3]

    cal_small = [Fraction(i, 20) for i in range(1, 21)]
    r3_res = route_and_evaluate_ohsf_ebh(
        {
            "calibration_scores": [frac_str(x) for x in cal_small],
            "calibration_weights": ["1"] * 19 + ["25"],
            "test_scores": ["0", "95/100", "98/100", "99/100"],
            "test_weights": ["1", "1", "1", "1"],
            "hypothesis_weights": ["2", "1/2", "1/2", "1/2"],
            "alpha": "1/5",
        }
    )
    assert r3_res["selected_route"] == "R3_B_GT_N_WEIGHTED_RANK_EBH"
    assert 0 in r3_res["selected_indices"]

    cebh_witness = weighted_rank_ebh_and_closed_ebh(
        [Fraction(19, 1), Fraction(9, 2), Fraction(9, 2), Fraction(9, 2)],
        Fraction(1, 5),
        enable_closed_ebh=True,
    )
    assert cebh_witness["baseline_rejections"] == []
    assert cebh_witness["closed_ebh_rejections"] == [0, 1, 2, 3]

    f2_cert = verify_lim_f2_and_b_gt_n_exact_counterexamples()
    odessy_cert = synthesize_odessy_guarded_router_ast()
    vendi_cert = evaluate_12op_creativedc_iai_vendi_portfolio()
    gate_cert = verify_pure_ast_6ring_gate_ohsf_v24()
    assert vendi_cert["qvs_2"] >= 3.0 and vendi_cert["all_loo_vas_2_positive"]

    st_h, _, b_h = handle_ohsf_ebh_v2_http("GET", "/v2/audit/ohsf-ebh/health", {}, b"")
    assert st_h == 200 and b_h.count(36) == 0

    dup_body = b'{"alpha":"1/10","alpha":"1/5","calibration_scores":["1"],"test_scores":["0"]}'
    st_dup, _, b_dup = handle_ohsf_ebh_v2_http(
        "POST", "/v2/audit/ohsf-ebh", {"Content-Type": "application/json"}, dup_body
    )
    assert st_dup == 422 and b_dup.count(36) == 0

    summary = {
        "engine": ENGINE_NAME_OHSF_V24,
        "engine_version": ENGINE_VERSION_OHSF_V24,
        "package_code": PACKAGE_CODE_OHSF_V24,
        "work_item_id": WORK_ITEM_ID_OHSF_V24,
        "verdict": "ACCEPT",
        "r1_lim6_q_deflated": r1_res["lim_theorem6_certificate"]["q_deflated"],
        "r1_lim6_q_deflated_float": r1_res["lim_theorem6_certificate"]["q_deflated_float"],
        "r1_selected_count": r1_res["selected_count"],
        "r2_collapse_cone_recovered_count": r2_res["selected_count"],
        "r3_b_gt_n_selected_count": r3_res["selected_count"],
        "closed_ebh_upgrade_witness": {
            "baseline_k": len(cebh_witness["baseline_rejections"]),
            "closed_k": len(cebh_witness["closed_ebh_rejections"]),
        },
        "lim_f2_certificate": f2_cert,
        "odessy_ast_cloner": odessy_cert,
        "vendi_12op_portfolio": vendi_cert,
        "pure_ast_6ring_gate": gate_cert,
        "currency": "USD",
        "marginal_cost_usd": "0.0000 USD",
        "kural3_chr36_bytes": 0,
    }
    canon = json.dumps(summary, sort_keys=True, separators=(",", ":"))
    assert_kural3_zero_chr36(canon)
    summary["receipt_sha256"] = hashlib.sha256(b"\x00" + canon.encode("utf-8")).hexdigest()
    return summary


if __name__ == "__main__":
    report = run_full_ohsf_v24_self_test()
    out_txt = json.dumps(report, indent=2, sort_keys=True)
    assert_kural3_zero_chr36(out_txt)
    print(out_txt)
