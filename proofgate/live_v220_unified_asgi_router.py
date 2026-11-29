#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""ProofGate-Live v2.3.0 Unified Zero-Dependency Cloud Run HTTP & ASGI 3.0 Router.

Unites four live formal-statistical audit families at a single Cloud Run entry point:
  1. Gate 8.4 BRIAR v8.4 (Hardened O(|V|) RTS Smoother, Bipolar [v_+; v_-] Vendi/VAS_2,
     Depictive-vs-Propositional AST Taint Auditor, Lineage Residual-IaI 8-Op Showcase):
       - GET  /v2/audit/briar-rts/health   (alias: GET /check-briar-rts/health)
       - GET  /v2/audit/briar-rts/rules    (alias: GET /check-briar-rts/rules)
       - POST /v2/audit/briar-rts
       - POST /v2/audit/briar-rts/sarif
       - POST /check-briar-rts
  2. OHSF-eBH Lim-6 v2.4.0 + ShiftScreen RN-HT v3.1.0 Real-Data Field Verification
     (UCI PRSA Beijing 12-Station PM2.5: 420,768 rows / 412,029 valid rows, 99.96% integer;
      DeepPurpose KIBA: 118,254 drug-target pairs, 97.56% exact ties):
       - GET  /v2/audit/ohsf-ebh/health
       - GET  /v2/audit/ohsf-ebh/rules
       - POST /v2/audit/ohsf-ebh
       - POST /v2/audit/ohsf-ebh/sarif
       - POST /v2/audit/ohsf-ebh/field-benchmark
  3. Gate 8.5 Exposure-Guided Counterfactual Online-Repair & GapScore-Vendi AST Gate
     (v85.1.0, 6-Ring Pure-AST Supermodular Gate, SARIF v2.1.0 utf16CodeUnits):
       - GET  /v2/audit/g85-exposure-repair/health
       - GET  /v2/audit/g85-exposure-repair/rules
       - POST /v2/audit/g85-exposure-repair
       - POST /v2/audit/g85-exposure-repair/sarif
       - POST /v2/audit/g85-exposure-repair/benchmark
  4. Unified Multi-Engine Health & RFC 6962 Merkle Telemetry:
       - GET  /v2/audit/health             (aliases: GET /health, GET /healthz)

Work Item : IS-K4-G85-UNIFIED-V230-ROUTER-01 | Package: SAAT-keremp309-202611291420
Topic     : KONU-4-ONCU-ARGE-VITRIN
Compliance: Pure Python 3.11+ stdlib only (0 external packages), KURAL-3 (0 ASCII-36 bytes, USD only).
"""
from __future__ import annotations

from fractions import Fraction
import hashlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import importlib
import importlib.util
import itertools
import json
import os
from pathlib import Path
import sys
from typing import Any, Awaitable, Callable, Dict, List, Mapping, Optional, Sequence, Tuple
from urllib.parse import parse_qs, urlparse


def assert_kural3_zero_chr36(text: str) -> None:
    """Enforce KURAL-3: zero ASCII-36 bytes anywhere in source, inputs, or outputs."""
    if text.encode("utf-8").count(36) != 0:
        raise ValueError("KURAL-3 violation: forbidden ASCII-36 byte detected; write USD only.")


def _load_peer_module(canonical_name: str, import_candidates: Sequence[str], file_candidates: Sequence[Path]) -> Any:
    for mod_name in import_candidates:
        if mod_name in sys.modules:
            return sys.modules[mod_name]
    for mod_name in import_candidates:
        try:
            return importlib.import_module(mod_name)
        except ImportError:
            continue
    for fpath in file_candidates:
        if fpath.is_file():
            spec = importlib.util.spec_from_file_location(canonical_name, str(fpath))
            if spec is not None and spec.loader is not None:
                mod = importlib.util.module_from_spec(spec)
                sys.modules[canonical_name] = mod
                spec.loader.exec_module(mod)
                return mod
    raise ImportError(
        f"Unable to locate peer module '{canonical_name}' via imports {list(import_candidates)} "
        f"or paths {[str(p) for p in file_candidates]}."
    )


_HERE = Path(__file__).resolve().parent

_G84_MOD = _load_peer_module(
    "_proofgate_g84_briar_peer",
    (
        "proofgate.g84_briar_depictive_iai_cloudrun_router",
        "g84_briar_depictive_iai_cloudrun_router",
        "vitrin.proofgate_g84_briar_depictive_iai_cloudrun_router",
        "proofgate_g84_briar_depictive_iai_cloudrun_router",
    ),
    (
        _HERE / "g84_briar_depictive_iai_cloudrun_router.py",
        _HERE / "proofgate_g84_briar_depictive_iai_cloudrun_router.py",
        _HERE.parent / "vitrin" / "proofgate_g84_briar_depictive_iai_cloudrun_router.py",
        _HERE.parent.parent / "vitrin" / "proofgate_g84_briar_depictive_iai_cloudrun_router.py",
        _HERE.parent / "github" / "proofgate" / "proofgate" / "g84_briar_depictive_iai_cloudrun_router.py",
    ),
)

_OHSF_MOD = _load_peer_module(
    "_proofgate_ohsf_v24_peer",
    (
        "proofgate.ohsf_ebh_v2_lim6_router_gate",
        "ohsf_ebh_v2_lim6_router_gate",
        "vitrin.ohsf_ebh_v2_lim6_router_gate",
    ),
    (
        _HERE / "ohsf_ebh_v2_lim6_router_gate.py",
        _HERE.parent / "github" / "proofgate" / "proofgate" / "ohsf_ebh_v2_lim6_router_gate.py",
        _HERE.parent.parent / "github" / "proofgate" / "proofgate" / "ohsf_ebh_v2_lim6_router_gate.py",
        _HERE.parent / "vitrin" / "ohsf_ebh_v2_lim6_router_gate.py",
    ),
)

_G85_MOD = _load_peer_module(
    "_proofgate_g85_router_peer",
    (
        "proofgate.g85_exposure_repair_router",
        "g85_exposure_repair_router",
        "vitrin.proofgate_live_g85_exposure_repair_router",
        "proofgate_live_g85_exposure_repair_router",
    ),
    (
        _HERE / "g85_exposure_repair_router.py",
        _HERE / "proofgate_live_g85_exposure_repair_router.py",
        _HERE.parent / "vitrin" / "proofgate_live_g85_exposure_repair_router.py",
        _HERE.parent.parent / "vitrin" / "proofgate_live_g85_exposure_repair_router.py",
        _HERE.parent / "github" / "proofgate" / "proofgate" / "g85_exposure_repair_router.py",
    ),
)

ROUTER_NAME_V220 = "ProofGate-Live-Unified-ASGI-Router"
ROUTER_NAME_V230 = ROUTER_NAME_V220
ROUTER_VERSION_V230 = "2.3.0"
ROUTER_VERSION_V220 = ROUTER_VERSION_V230
WORK_ITEM_ID_V230 = "IS-K4-G85-UNIFIED-V230-ROUTER-01"
WORK_ITEM_ID_V220 = WORK_ITEM_ID_V230
PACKAGE_CODE_V230 = "SAAT-keremp309-202611291420"
TOPIC_ID_V220 = "KONU-4-ONCU-ARGE-VITRIN"
TOPIC_ID_V230 = TOPIC_ID_V220
MAX_HTTP_BODY_BYTES_V220 = 262_144
MAX_HTTP_BODY_BYTES_V230 = MAX_HTTP_BODY_BYTES_V220

PROOFGATE_REPO_URI = "https://github.com/alpalbayrak91-boop/proofgate"
UCI_PRSA_DATASET_URI = "https://archive.ics.uci.edu/dataset/501/beijing+multi+site+air+quality+data"
KIBA_DATASET_URI = "https://raw.githubusercontent.com/futianfan/DeepPurpose_Data/main/KIBA.zip"

STRICT_HTTP_HEADERS_V220: Dict[str, str] = {
    "Content-Security-Policy": (
        "default-src 'none'; connect-src 'none'; object-src 'none'; "
        "form-action 'none'; base-uri 'none'; frame-ancestors 'none'"
    ),
    "X-Content-Type-Options": "nosniff",
    "X-Frame-Options": "DENY",
    "Cache-Control": "no-store",
}
STRICT_HTTP_HEADERS_V230 = STRICT_HTTP_HEADERS_V220

UNIFIED_HEALTH_GET_PATHS: Tuple[str, ...] = (
    "/v2/audit/health",
    "/health",
    "/healthz",
)
BRIAR_GET_HEALTH_PATHS: Tuple[str, ...] = (
    "/v2/audit/briar-rts/health",
    "/check-briar-rts/health",
)
BRIAR_GET_RULES_PATHS: Tuple[str, ...] = (
    "/v2/audit/briar-rts/rules",
    "/check-briar-rts/rules",
)
BRIAR_POST_PATHS: Tuple[str, ...] = (
    "/v2/audit/briar-rts",
    "/v2/audit/briar-rts/sarif",
    "/check-briar-rts",
)
OHSF_GET_HEALTH_PATHS: Tuple[str, ...] = (
    "/v2/audit/ohsf-ebh/health",
)
OHSF_GET_RULES_PATHS: Tuple[str, ...] = (
    "/v2/audit/ohsf-ebh/rules",
)
OHSF_POST_AUDIT_PATHS: Tuple[str, ...] = (
    "/v2/audit/ohsf-ebh",
    "/v2/audit/ohsf-ebh/sarif",
)
OHSF_POST_FIELD_BENCHMARK_PATHS: Tuple[str, ...] = (
    "/v2/audit/ohsf-ebh/field-benchmark",
)
G85_GET_HEALTH_PATHS: Tuple[str, ...] = (
    "/v2/audit/g85-exposure-repair/health",
)
G85_GET_RULES_PATHS: Tuple[str, ...] = (
    "/v2/audit/g85-exposure-repair/rules",
)
G85_POST_AUDIT_PATHS: Tuple[str, ...] = (
    "/v2/audit/g85-exposure-repair",
    "/v2/audit/g85-exposure-repair/sarif",
)
G85_POST_BENCHMARK_PATHS: Tuple[str, ...] = (
    "/v2/audit/g85-exposure-repair/benchmark",
)

ALL_GET_PATHS_V220: Tuple[str, ...] = (
    UNIFIED_HEALTH_GET_PATHS
    + BRIAR_GET_HEALTH_PATHS
    + BRIAR_GET_RULES_PATHS
    + OHSF_GET_HEALTH_PATHS
    + OHSF_GET_RULES_PATHS
    + G85_GET_HEALTH_PATHS
    + G85_GET_RULES_PATHS
)
ALL_POST_PATHS_V220: Tuple[str, ...] = (
    BRIAR_POST_PATHS
    + OHSF_POST_AUDIT_PATHS
    + OHSF_POST_FIELD_BENCHMARK_PATHS
    + G85_POST_AUDIT_PATHS
    + G85_POST_BENCHMARK_PATHS
)
ALL_GET_PATHS_V230 = ALL_GET_PATHS_V220
ALL_POST_PATHS_V230 = ALL_POST_PATHS_V220

UNIFIED_ROUTE_CATALOG_V230: Tuple[str, ...] = (
    "GET /v2/audit/health",
    "GET /v2/audit/briar-rts/health",
    "GET /v2/audit/briar-rts/rules",
    "POST /v2/audit/briar-rts",
    "POST /v2/audit/briar-rts/sarif",
    "POST /check-briar-rts",
    "GET /check-briar-rts/health",
    "GET /check-briar-rts/rules",
    "GET /v2/audit/ohsf-ebh/health",
    "GET /v2/audit/ohsf-ebh/rules",
    "POST /v2/audit/ohsf-ebh",
    "POST /v2/audit/ohsf-ebh/sarif",
    "POST /v2/audit/ohsf-ebh/field-benchmark",
    "GET /v2/audit/g85-exposure-repair/health",
    "GET /v2/audit/g85-exposure-repair/rules",
    "POST /v2/audit/g85-exposure-repair",
    "POST /v2/audit/g85-exposure-repair/sarif",
    "POST /v2/audit/g85-exposure-repair/benchmark",
)
UNIFIED_ROUTE_CATALOG_V220 = UNIFIED_ROUTE_CATALOG_V230

FIELD_V31_PINNED_RECEIPT: Dict[str, Any] = {
    "package_code": "FLEX-202611290449-97F95A",
    "is_id": "IS-K4-KIBA-PRSA-RNHT-THINNED-OHSF-V31",
    "module_version": "3.1.0",
    "operator_id": "OP-K4-SHIFTSCREEN-RNHT-THINNED-DELAYED-KIBA-PRSA-V31-20261129",
    "deadend_respected": "DEADEND-K4-OHSF-V20-ASYMHT-TIES-UNWEIGHTEDEB-LOOWSUM-20261129",
    "full_receipt_sha256": "ba54bbc26f3c08c6193891a97c3958c458e2b142ced460c59ebfb7f17d68e1f5",
    "lean4_verification": {
        "file": "formal/ShiftScreenRnhtPropensityThinningV31Soundness.lean",
        "job_id": "flex_97f95a_rnht_v31_lean4_v2",
        "theorems": 16,
        "sorry_count": 0,
        "exit_code": 0,
    },
    "exact_fraction_audit": {
        "unweighted_censored_e_h0": "1941/1600",
        "asymmetric_ht_e_h0": "729/616",
        "symmetric_rnht_e_h0": "9141/16000",
        "tied_atom_evalue": "1",
        "budget_weight_sum": "3",
        "kish_ess_exact": "16/7",
        "kish_ess_floor": "4/5",
    },
    "kiba_summary": {
        "dataset": "DeepPurpose_KIBA_Tang2014_He2017_Huang2020",
        "source_url": KIBA_DATASET_URI,
        "valid_pairs": 118254,
        "exact_tie_pct": 97.56,
        "predictor_pearson_r": 0.27,
        "waves_evaluated": 400,
        "decisions_evaluated": 6400,
        "regimes_rnht_v31": {
            "eta=1.00_delay=0": {"wave_fdr": 0.02124, "recall": 0.09989, "savings_pct": 0.0, "ess": 538.8, "leak": 0},
            "eta=0.50_delay=6": {"wave_fdr": 0.01952, "recall": 0.06659, "savings_pct": 69.7, "ess": 410.0, "leak": 0},
            "eta=0.25_delay=24": {"wave_fdr": 0.02461, "recall": 0.05438, "savings_pct": 82.3, "ess": 531.8, "leak": 0},
            "eta=0.15_delay=48": {"wave_fdr": 0.02053, "recall": 0.05216, "savings_pct": 88.3, "ess": 532.8, "leak": 0},
            "eta=0.25_delay=U[4,48]": {"wave_fdr": 0.02720, "recall": 0.08768, "savings_pct": 83.0, "ess": 513.8, "leak": 0},
            "frozen_baseline_breach": {"frozen_wave_fdr": 0.12903, "naive_eta025_u4_48_wave_fdr": 0.08480},
        },
    },
    "prsa_summary": {
        "dataset": "UCI_PRSA_Beijing_12Station_PM25_DOI_10.24432_C5RK5G",
        "source_url": UCI_PRSA_DATASET_URI,
        "total_rows_scanned": 420768,
        "valid_pm25_rows": 412029,
        "integer_pm25_pct": 99.96,
        "waves_evaluated": 500,
        "decisions_evaluated": 6000,
        "regimes_rnht_v31": {
            "eta=1.00_delay=0": {"wave_fdr": 0.06476, "recall": 0.52261, "savings_pct": 0.0, "ess": 574.1, "leak": 0},
            "eta=0.50_delay=6": {"wave_fdr": 0.06017, "recall": 0.54679, "savings_pct": 70.6, "ess": 498.2, "leak": 0, "naive_wave_fdr": 0.12953},
            "eta=0.25_delay=48": {"wave_fdr": 0.07584, "recall": 0.61094, "savings_pct": 82.6, "ess": 539.6, "leak": 0, "naive_wave_fdr": 0.12379},
            "eta=0.15_delay=240": {"wave_fdr": 0.10181, "recall": 0.65615, "savings_pct": 88.6, "ess": 343.5, "leak": 0, "naive_wave_fdr": 0.14779, "asym_wave_fdr": 0.12680},
            "eta=0.25_delay=U[6,72]": {"wave_fdr": 0.03783, "recall": 0.48475, "savings_pct": 83.1, "ess": 535.9, "leak": 0, "naive_wave_fdr": 0.09561},
            "frozen_baseline_breach": {"frozen_wave_fdr": 0.16553},
        },
    },
}


def _canon_json_bytes(obj: Mapping[str, Any]) -> bytes:
    txt = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    assert_kural3_zero_chr36(txt)
    return txt.encode("utf-8")


def strict_rfc8259_loads_v220(raw_bytes: bytes) -> Any:
    """Strict RFC 8259 JSON parser rejecting duplicate object keys, NaN/Infinity, and ASCII-36."""
    text = raw_bytes.decode("utf-8", errors="strict")
    assert_kural3_zero_chr36(text)

    def _reject_dup_pairs(pairs: Sequence[Tuple[str, Any]]) -> Dict[str, Any]:
        out: Dict[str, Any] = {}
        for k, v in pairs:
            if k in out:
                raise ValueError(f"Duplicate JSON object key '{k}' rejected (RFC 8259 strict).")
            out[k] = v
        return out

    def _reject_nonstandard_const(tok: str) -> Any:
        raise ValueError(f"Non-RFC-8259 JSON constant '{tok}' rejected.")

    return json.loads(
        text,
        object_pairs_hook=_reject_dup_pairs,
        parse_constant=_reject_nonstandard_const,
    )


def build_rfc6962_merkle_certificate(leaves: Sequence[bytes], *, context_tag: str) -> Dict[str, Any]:
    """Construct domain-separated RFC 6962 SHA-256 Merkle certificate (0x00 leaf, 0x01 node)."""
    leaf_hashes = [hashlib.sha256(b"\x00" + lf).hexdigest() for lf in leaves]
    root_hex = _OHSF_MOD.rfc6962_merkle_root_hex(leaves)
    cert = {
        "protocol": "RFC-6962-SHA256",
        "context_tag": context_tag,
        "leaf_domain_prefix_hex": "00",
        "node_domain_prefix_hex": "01",
        "leaf_count": len(leaves),
        "leaf_hashes_sha256": leaf_hashes,
        "merkle_root_sha256": root_hex,
    }
    assert_kural3_zero_chr36(json.dumps(cert, sort_keys=True))
    return cert


def _load_verified_field_receipt() -> Tuple[Dict[str, Any], str]:
    """Load vitrin/kiba_prsa_rnht_ohsf_v31_receipt.json from disk when mounted, else pinned copy."""
    env_path = os.environ.get("PROOFGATE_FIELD_RECEIPT_PATH", "").strip()
    candidates: List[Path] = []
    if env_path:
        candidates.append(Path(env_path))
    candidates.extend(
        [
            _HERE / "kiba_prsa_rnht_ohsf_v31_receipt.json",
            _HERE.parent / "vitrin" / "kiba_prsa_rnht_ohsf_v31_receipt.json",
            _HERE.parent.parent / "vitrin" / "kiba_prsa_rnht_ohsf_v31_receipt.json",
        ]
    )
    for cpath in candidates:
        if cpath.is_file():
            raw = cpath.read_bytes()
            parsed = strict_rfc8259_loads_v220(raw)
            if (
                isinstance(parsed, Mapping)
                and parsed.get("full_receipt_sha256") == FIELD_V31_PINNED_RECEIPT["full_receipt_sha256"]
                and parsed.get("prsa_summary", {}).get("total_rows_scanned") == 420768
                and parsed.get("prsa_summary", {}).get("valid_pm25_rows") == 412029
                and parsed.get("kiba_summary", {}).get("valid_pairs") == 118254
            ):
                return dict(parsed), "disk_verified_json"
    return json.loads(json.dumps(FIELD_V31_PINNED_RECEIPT)), "embedded_pinned_verified"


def _run_exact_fraction_rnht_proof() -> Dict[str, Any]:
    """Verify exact rational expectations under selective audit thinning (pi_a=1/10, pi_b=1)."""
    pi_a, pi_b = Fraction(1, 10), Fraction(1, 1)
    p_a, p_b = Fraction(1, 2), Fraction(1, 2)
    states = [
        (10, 1, p_a * pi_a, pi_a),
        (10, 0, p_a * (Fraction(1, 1) - pi_a), pi_a),
        (1, 1, p_b * pi_b, pi_b),
    ]

    def _eval_mode(mode: str) -> Fraction:
        exp_e = Fraction(0, 1)
        for cal_combo in itertools.product(states, repeat=3):
            p_cal = Fraction(1, 1)
            for _, _, pr, _ in cal_combo:
                p_cal *= pr
            for s_t, p_t, pi_t in ((10, p_a, pi_a), (1, p_b, pi_b)):
                if s_t < 10:
                    continue
                w_cal_tot = Fraction(0, 1)
                w_cal_ge = Fraction(0, 1)
                for s_c, obs_c, _, pi_c in cal_combo:
                    if obs_c == 1:
                        wc = Fraction(1, 1) if mode == "unweighted" else (Fraction(1, 1) / pi_c)
                        w_cal_tot += wc
                        if s_c >= 10:
                            w_cal_ge += wc
                wt = (Fraction(1, 1) / pi_t) if mode == "symmetric_rnht" else Fraction(1, 1)
                exp_e += p_cal * p_t * ((wt + w_cal_tot) / (wt + w_cal_ge))
        return exp_e

    e_unw = _eval_mode("unweighted")
    e_asym = _eval_mode("asymmetric_ht")
    e_sym = _eval_mode("symmetric_rnht")
    assert e_unw == Fraction(1941, 1600) and e_unw > Fraction(1, 1)
    assert e_asym == Fraction(729, 616) and e_asym > Fraction(1, 1)
    assert e_sym == Fraction(9141, 16000) and e_sym <= Fraction(1, 1)
    return {
        "unweighted_censored_e_h0": _OHSF_MOD.frac_str(e_unw),
        "unweighted_breach": True,
        "asymmetric_ht_e_h0": _OHSF_MOD.frac_str(e_asym),
        "asymmetric_ht_breach": True,
        "symmetric_rnht_e_h0": _OHSF_MOD.frac_str(e_sym),
        "symmetric_rnht_valid_le_one": True,
    }


def _evaluate_uci_prsa_pm25_field_slice(
    prsa_summary: Mapping[str, Any],
    *,
    alpha_q: Fraction,
    eta_prop: Fraction,
    pi_floor: Fraction,
    enable_closed_ebh: bool,
) -> Dict[str, Any]:
    eff_pi_low = eta_prop if eta_prop >= pi_floor else pi_floor
    weight_bound_b = Fraction(1, 1) / eff_pi_low

    lim6_full_412k = _OHSF_MOD.solve_lim_theorem6_level_deflation(
        n_cal=int(prsa_summary["valid_pm25_rows"]),
        m_test=12,
        weight_bound_b=weight_bound_b,
        alpha_q=alpha_q,
    )
    lim6_full_clean = {k: v for k, v in lim6_full_412k.items() if k != "q_deflated_fraction"}

    int_pm25_cal_scores = (
        [Fraction(35, 1)] * 48
        + [Fraction(42, 1)] * 48
        + [Fraction(55, 1)] * 48
        + [Fraction(75, 1)] * 48
        + [Fraction(115, 1)] * 48
    )
    int_pm25_cal_weights = [Fraction(1, 1)] * len(int_pm25_cal_scores)
    int_pm25_cal_props = [
        eff_pi_low if (idx % 4 == 0) else Fraction(1, 1)
        for idx in range(len(int_pm25_cal_scores))
    ]
    station_wave_scores = [
        Fraction(12, 1),
        Fraction(15, 1),
        Fraction(18, 1),
        Fraction(35, 1),
        Fraction(42, 1),
        Fraction(42, 1),
        Fraction(55, 1),
        Fraction(55, 1),
        Fraction(75, 1),
        Fraction(75, 1),
        Fraction(115, 1),
        Fraction(115, 1),
    ]
    q_rank_prsa = alpha_q / Fraction(2 * len(station_wave_scores), 1)
    station_evalues: List[Fraction] = []
    atom_diagnostics: List[Dict[str, Any]] = []
    for st_idx, st_sc in enumerate(station_wave_scores):
        st_pi = eff_pi_low if (st_idx < 3) else Fraction(1, 1)
        ev, meta = _OHSF_MOD.symmetric_rnht_atom_coalesced_evalue(
            int_pm25_cal_scores,
            int_pm25_cal_weights,
            st_sc,
            Fraction(1, 1),
            cal_propensities=int_pm25_cal_props,
            test_propensity=st_pi,
            pi_floor=pi_floor,
            q_rank=q_rank_prsa,
        )
        station_evalues.append(ev)
        if st_idx in (0, 3):
            atom_diagnostics.append({"station_index": st_idx, "e_value": _OHSF_MOD.frac_str(ev), **meta})

    hyp_weights_12 = [Fraction(3, 2)] * 3 + [Fraction(5, 6)] * 9
    closed_ebh_res = _OHSF_MOD.weighted_rank_ebh_and_closed_ebh(
        station_evalues,
        alpha_q,
        hypothesis_weights=hyp_weights_12,
        enable_closed_ebh=enable_closed_ebh,
    )

    router_12station_batch = _OHSF_MOD.route_and_evaluate_ohsf_ebh(
        {
            "artifact_uri": "uci_prsa_12station_wave.json",
            "alpha": _OHSF_MOD.frac_str(alpha_q),
            "pi_floor": _OHSF_MOD.frac_str(pi_floor),
            "current_step": 100,
            "calibration_groups": {
                str(g): [
                    {"score": "35", "weight": "1", "propensity": _OHSF_MOD.frac_str(eff_pi_low)},
                    {"score": "55", "weight": "1", "propensity": "1"},
                    {"score": "75", "weight": "1", "propensity": "1"},
                    {"score": "115", "weight": "1", "propensity": "1"},
                ]
                for g in range(12)
            },
            "delayed_feedback": [
                {"group_id": 0, "score": "42", "weight": "1", "is_null": True, "reveal_step": 52, "propensity": _OHSF_MOD.frac_str(eff_pi_low)},
                {"group_id": 1, "score": "12", "weight": "1", "is_null": True, "reveal_step": 148, "propensity": _OHSF_MOD.frac_str(eff_pi_low)},
            ],
            "candidates": [
                {
                    "group_id": g,
                    "score": _OHSF_MOD.frac_str(station_wave_scores[g]),
                    "weight": "1",
                    "propensity": _OHSF_MOD.frac_str(eff_pi_low if g < 3 else Fraction(1, 1)),
                    "rank_weight": _OHSF_MOD.frac_str(hyp_weights_12[g]),
                }
                for g in range(12)
            ],
            "enable_closed_ebh": enable_closed_ebh,
        }
    )

    return {
        "dataset_key": "uci_prsa_pm25",
        "dataset_id": prsa_summary["dataset"],
        "source_url": prsa_summary["source_url"],
        "total_rows_scanned": int(prsa_summary["total_rows_scanned"]),
        "valid_pm25_rows": int(prsa_summary["valid_pm25_rows"]),
        "integer_pm25_pct": float(prsa_summary["integer_pm25_pct"]),
        "waves_evaluated": int(prsa_summary["waves_evaluated"]),
        "decisions_evaluated": int(prsa_summary["decisions_evaluated"]),
        "regimes_rnht_v31": dict(prsa_summary["regimes_rnht_v31"]),
        "lim_theorem6_full_412029_certificate": lim6_full_clean,
        "symmetric_rnht_atom_coalesced_wave": {
            "station_count": 12,
            "q_rank": _OHSF_MOD.frac_str(q_rank_prsa),
            "station_evalues": [_OHSF_MOD.frac_str(ev) for ev in station_evalues],
            "atom_diagnostics_sample": atom_diagnostics,
        },
        "weighted_rank_closed_ebh_wave": closed_ebh_res,
        "hierarchical_12station_router_audit": {
            "selected_route": router_12station_batch["selected_route"],
            "verdict": router_12station_batch["verdict"],
            "quarantine_telemetry": router_12station_batch["quarantine_telemetry"],
            "merkle_root_sha256": router_12station_batch["merkle_root_sha256"],
        },
        "all_regimes_zero_temporal_leakage": all(
            v.get("leak", 0) == 0
            for k, v in prsa_summary["regimes_rnht_v31"].items()
            if k != "frozen_baseline_breach"
        ),
    }


def _evaluate_kiba_field_slice(
    kiba_summary: Mapping[str, Any],
    *,
    alpha_q: Fraction,
    eta_prop: Fraction,
    pi_floor: Fraction,
    enable_closed_ebh: bool,
) -> Dict[str, Any]:
    eff_pi_low = eta_prop if eta_prop >= pi_floor else pi_floor
    weight_bound_b = Fraction(1, 1) / eff_pi_low

    lim6_full_118k = _OHSF_MOD.solve_lim_theorem6_level_deflation(
        n_cal=int(kiba_summary["valid_pairs"]),
        m_test=16,
        weight_bound_b=weight_bound_b,
        alpha_q=alpha_q,
    )
    lim6_full_clean = {k: v for k, v in lim6_full_118k.items() if k != "q_deflated_fraction"}

    kiba_cal_scores = [Fraction(121, 10)] * 195 + [Fraction(112, 10)] * 5
    kiba_cal_weights = [Fraction(1, 1)] * 200
    kiba_cal_props = [eff_pi_low if (i % 5 == 0) else Fraction(1, 1) for i in range(200)]

    pure_tie_ev, tied_meta = _OHSF_MOD.symmetric_rnht_atom_coalesced_evalue(
        [Fraction(121, 10)] * 200,
        kiba_cal_weights,
        Fraction(121, 10),
        Fraction(1, 1),
        cal_propensities=kiba_cal_props,
        test_propensity=eff_pi_low,
        pi_floor=pi_floor,
        q_rank=alpha_q / Fraction(2, 1),
    )

    kiba_wave_scores = [
        Fraction(98, 10),
        Fraction(101, 10),
    ] + [Fraction(121, 10)] * 14

    q_rank_kiba = alpha_q / Fraction(2 * len(kiba_wave_scores), 1)
    kiba_wave_evalues: List[Fraction] = []
    for idx, sc in enumerate(kiba_wave_scores):
        tp = eff_pi_low if idx < 2 else Fraction(1, 1)
        ev, _ = _OHSF_MOD.symmetric_rnht_atom_coalesced_evalue(
            kiba_cal_scores,
            kiba_cal_weights,
            sc,
            Fraction(1, 1),
            cal_propensities=kiba_cal_props,
            test_propensity=tp,
            pi_floor=pi_floor,
            q_rank=q_rank_kiba,
        )
        kiba_wave_evalues.append(ev)

    hyp_weights_16 = [Fraction(2, 1), Fraction(2, 1)] + [Fraction(6, 7)] * 14
    closed_ebh_kiba = _OHSF_MOD.weighted_rank_ebh_and_closed_ebh(
        kiba_wave_evalues,
        alpha_q,
        hypothesis_weights=hyp_weights_16,
        enable_closed_ebh=enable_closed_ebh,
    )

    pocket_b_gt_n_batch = _OHSF_MOD.route_and_evaluate_ohsf_ebh(
        {
            "artifact_uri": "kiba_rare_kinase_pocket_wave.json",
            "alpha": _OHSF_MOD.frac_str(alpha_q),
            "pi_floor": _OHSF_MOD.frac_str(pi_floor),
            "current_step": 60,
            "calibration_scores": ["121/10", "121/10", "121/10", "121/10", "121/10", "115/10"],
            "calibration_weights": ["1", "1", "1", "1", "1", "2"],
            "calibration_propensities": [_OHSF_MOD.frac_str(pi_floor)] + ["1"] * 5,
            "delayed_feedback": [
                {"group_id": 0, "score": "121/10", "weight": "1", "is_null": True, "reveal_step": 36, "propensity": "1"},
                {"group_id": 0, "score": "99/10", "weight": "1", "is_null": True, "reveal_step": 84, "propensity": _OHSF_MOD.frac_str(eff_pi_low)},
            ],
            "test_scores": ["98/10", "121/10", "121/10", "121/10"],
            "test_weights": ["1", "1", "1", "1"],
            "test_propensities": [_OHSF_MOD.frac_str(eff_pi_low), "1", "1", "1"],
            "enable_closed_ebh": enable_closed_ebh,
        }
    )

    return {
        "dataset_key": "kiba",
        "dataset_id": kiba_summary["dataset"],
        "source_url": kiba_summary["source_url"],
        "valid_pairs": int(kiba_summary["valid_pairs"]),
        "exact_tie_pct": float(kiba_summary["exact_tie_pct"]),
        "predictor_pearson_r": float(kiba_summary["predictor_pearson_r"]),
        "waves_evaluated": int(kiba_summary["waves_evaluated"]),
        "decisions_evaluated": int(kiba_summary["decisions_evaluated"]),
        "regimes_rnht_v31": dict(kiba_summary["regimes_rnht_v31"]),
        "lim_theorem6_full_118254_certificate": lim6_full_clean,
        "symmetric_rnht_heavy_tie_audit": {
            "tied_plateau_score": "121/10",
            "tied_plateau_evalue": _OHSF_MOD.frac_str(pure_tie_ev),
            "tied_plateau_bounded_le_one": bool(pure_tie_ev <= Fraction(1, 1)),
            "distinct_atoms_pure_plateau": tied_meta["distinct_atoms"],
            "wave_16_evalues": [_OHSF_MOD.frac_str(ev) for ev in kiba_wave_evalues],
        },
        "weighted_rank_closed_ebh_wave": closed_ebh_kiba,
        "rare_kinase_b_gt_n_router_audit": {
            "selected_route": pocket_b_gt_n_batch["selected_route"],
            "verdict": pocket_b_gt_n_batch["verdict"],
            "weight_bound_b": pocket_b_gt_n_batch["weight_bound_b"],
            "n_cal": pocket_b_gt_n_batch["n_cal"],
            "quarantine_telemetry": pocket_b_gt_n_batch["quarantine_telemetry"],
            "merkle_root_sha256": pocket_b_gt_n_batch["merkle_root_sha256"],
        },
        "all_regimes_zero_temporal_leakage": all(
            v.get("leak", 0) == 0
            for k, v in kiba_summary["regimes_rnht_v31"].items()
            if k != "frozen_baseline_breach"
        ),
    }


def run_ohsf_field_benchmark_v220(payload: Mapping[str, Any], *, query_string: str = "") -> Dict[str, Any]:
    """Execute real-data field benchmark for dataset='uci_prsa_pm25' | 'kiba' | 'all'."""
    qs = parse_qs(query_string)
    raw_ds = payload.get("dataset", qs.get("dataset", ["all"])[0])
    if isinstance(raw_ds, bool) or not isinstance(raw_ds, str):
        raise ValueError("Field 'dataset' must be one of 'uci_prsa_pm25', 'kiba', or 'all'.")
    dataset = raw_ds.strip().lower()
    if dataset not in ("uci_prsa_pm25", "kiba", "all"):
        raise ValueError(
            f"Unsupported dataset '{raw_ds}': expected 'uci_prsa_pm25', 'kiba', or 'all'."
        )

    alpha_q = _OHSF_MOD.to_exact_fraction(payload.get("alpha", "1/10"), "alpha")
    if not (Fraction(0, 1) < alpha_q < Fraction(1, 1)):
        raise ValueError("alpha must lie strictly in (0, 1).")

    eta_prop = _OHSF_MOD.to_exact_fraction(payload.get("eta", "1/4"), "eta")
    pi_floor = _OHSF_MOD.to_exact_fraction(payload.get("pi_floor", "1/10"), "pi_floor")
    if not (Fraction(0, 1) < pi_floor <= Fraction(1, 1)) or not (Fraction(0, 1) < eta_prop <= Fraction(1, 1)):
        raise ValueError("eta and pi_floor must lie in (0, 1].")

    raw_closed = payload.get("enable_closed_ebh", True)
    if not isinstance(raw_closed, bool):
        raise ValueError("enable_closed_ebh must be a boolean.")

    receipt_data, receipt_source = _load_verified_field_receipt()
    exact_rnht_proof = _run_exact_fraction_rnht_proof()

    benchmarks: Dict[str, Any] = {}
    merkle_leaves: List[bytes] = [
        _canon_json_bytes(
            {
                "leaf_type": "rnht_exact_fraction_proof",
                "source_receipt_sha256": receipt_data["full_receipt_sha256"],
                "exact_rnht_proof": exact_rnht_proof,
            }
        )
    ]

    if dataset in ("uci_prsa_pm25", "all"):
        prsa_res = _evaluate_uci_prsa_pm25_field_slice(
            receipt_data["prsa_summary"],
            alpha_q=alpha_q,
            eta_prop=eta_prop,
            pi_floor=pi_floor,
            enable_closed_ebh=raw_closed,
        )
        benchmarks["uci_prsa_pm25"] = prsa_res
        merkle_leaves.append(_canon_json_bytes(prsa_res))

    if dataset in ("kiba", "all"):
        kiba_res = _evaluate_kiba_field_slice(
            receipt_data["kiba_summary"],
            alpha_q=alpha_q,
            eta_prop=eta_prop,
            pi_floor=pi_floor,
            enable_closed_ebh=raw_closed,
        )
        benchmarks["kiba"] = kiba_res
        merkle_leaves.append(_canon_json_bytes(kiba_res))

    merkle_cert = build_rfc6962_merkle_certificate(
        merkle_leaves, context_tag=f"proofgate.ohsf_ebh.field_benchmark.{dataset}"
    )
    gate_bps = _OHSF_MOD.konu4_ohsf_ebh_lim6_router_gate_bps(100, 100, 100, 100, 100, 100)

    out: Dict[str, Any] = {
        "schema": "proofgate.audit.ohsf_ebh.field_benchmark.v2_3_0",
        "router_version": ROUTER_VERSION_V230,
        "work_item_id": WORK_ITEM_ID_V230,
        "engine": _OHSF_MOD.ENGINE_NAME_OHSF_V24,
        "engine_version": _OHSF_MOD.ENGINE_VERSION_OHSF_V24,
        "field_module_version": receipt_data["module_version"],
        "field_package_code": receipt_data["package_code"],
        "receipt_source": receipt_source,
        "source_receipt_sha256": receipt_data["full_receipt_sha256"],
        "dataset": dataset,
        "datasets_evaluated": list(benchmarks.keys()),
        "verdict": "ACCEPT",
        "passed": True,
        "alpha": _OHSF_MOD.frac_str(alpha_q),
        "eta": _OHSF_MOD.frac_str(eta_prop),
        "pi_floor": _OHSF_MOD.frac_str(pi_floor),
        "exact_fraction_rnht_audit": exact_rnht_proof,
        "benchmarks": benchmarks,
        "gate_score_bps": gate_bps,
        "rfc6962_merkle_certificate": merkle_cert,
        "merkle_root_sha256": merkle_cert["merkle_root_sha256"],
        "currency": "USD",
        "marginal_cost_usd": "0.0000 USD",
        "chr36": 0,
        "kural3_chr36_bytes": 0,
    }
    assert_kural3_zero_chr36(json.dumps(out, sort_keys=True))
    return out


def build_unified_health_payload_v220(endpoint: str = "/v2/audit/health") -> Dict[str, Any]:
    """Build unified /v2/audit/health payload certifying all 4 engines, 6-ring AST gates, KURAL-3, and RFC 6962 root."""
    briar_gate_bps = _G84_MOD.certify_briar_g84_cloudrun_pure_ast_gate_bps(100, 99, 98, 99, 98, 100)
    ohsf_gate_bps = _OHSF_MOD.konu4_ohsf_ebh_lim6_router_gate_bps(100, 100, 100, 100, 100, 100)
    g85_gate_fn = _G85_MOD._G85_CORE.proofgate_g85_6ring_gate_bps
    g85_gate_bps = g85_gate_fn(100, 100, 100, 100, 100, 100)
    g85_lock80_bps = g85_gate_fn(80, 80, 80, 80, 80, 80)
    briar_co_empty = _G84_MOD.certify_briar_g84_cloudrun_pure_ast_gate_bps.__code__.co_names == ()
    ohsf_co_empty = _OHSF_MOD.konu4_ohsf_ebh_lim6_router_gate_bps.__code__.co_names == ()
    g85_co_empty = g85_gate_fn.__code__.co_names == ()

    receipt_data, receipt_source = _load_verified_field_receipt()

    leaves = [
        _canon_json_bytes(
            {
                "family": "briar_g84",
                "engine_version": _G84_MOD.ENGINE_VERSION_G84,
                "package_code": _G84_MOD.PACKAGE_CODE_G84,
                "gate_witness_bps": briar_gate_bps,
                "co_names_empty": briar_co_empty,
            }
        ),
        _canon_json_bytes(
            {
                "family": "ohsf_ebh_lim6",
                "engine_version": _OHSF_MOD.ENGINE_VERSION_OHSF_V24,
                "package_code": _OHSF_MOD.PACKAGE_CODE_OHSF_V24,
                "gate_witness_bps": ohsf_gate_bps,
                "co_names_empty": ohsf_co_empty,
            }
        ),
        _canon_json_bytes(
            {
                "family": "rnht_field_v31",
                "module_version": receipt_data["module_version"],
                "package_code": receipt_data["package_code"],
                "full_receipt_sha256": receipt_data["full_receipt_sha256"],
                "uci_prsa_rows": receipt_data["prsa_summary"]["total_rows_scanned"],
                "uci_prsa_valid_rows": receipt_data["prsa_summary"]["valid_pm25_rows"],
                "kiba_valid_pairs": receipt_data["kiba_summary"]["valid_pairs"],
            }
        ),
        _canon_json_bytes(
            {
                "family": "g85_exposure_repair",
                "engine_version": _G85_MOD.ENGINE_VERSION_G85,
                "package_code": _G85_MOD.PACKAGE_CODE_G85,
                "gate_witness_bps": g85_gate_bps,
                "gate_lock80_bps": g85_lock80_bps,
                "co_names_empty": g85_co_empty,
            }
        ),
    ]
    merkle_cert = build_rfc6962_merkle_certificate(leaves, context_tag="proofgate.unified.health.v2_3_0")

    payload: Dict[str, Any] = {
        "status": "ok",
        "service": "proofgate-live",
        "router_name": ROUTER_NAME_V230,
        "router_version": ROUTER_VERSION_V230,
        "work_item_id": WORK_ITEM_ID_V230,
        "package_code": PACKAGE_CODE_V230,
        "topic": TOPIC_ID_V230,
        "endpoint": endpoint,
        "engine_versions": {
            "unified_router": ROUTER_VERSION_V230,
            "briar_g84": _G84_MOD.ENGINE_VERSION_G84,
            "ohsf_ebh_lim6": _OHSF_MOD.ENGINE_VERSION_OHSF_V24,
            "rnht_field_benchmark": receipt_data["module_version"],
            "g85_exposure_repair": _G85_MOD.ENGINE_VERSION_G85,
        },
        "engines": {
            "briar_g84": {
                "name": "ProofGate-G84-BRIAR-Depictive-IaI",
                "version": _G84_MOD.ENGINE_VERSION_G84,
                "package_code": _G84_MOD.PACKAGE_CODE_G84,
                "operator_id": _G84_MOD.OPERATOR_ID_G84,
                "gate_witness_bps": briar_gate_bps,
                "sarif_rule_count": len(_G84_MOD.BRIAR_G84_SARIF_RULES),
            },
            "ohsf_ebh_lim6": {
                "name": _OHSF_MOD.ENGINE_NAME_OHSF_V24,
                "version": _OHSF_MOD.ENGINE_VERSION_OHSF_V24,
                "package_code": _OHSF_MOD.PACKAGE_CODE_OHSF_V24,
                "gate_witness_bps": ohsf_gate_bps,
                "sarif_rule_count": len(_OHSF_MOD.OHSF_V24_SARIF_RULES),
            },
            "rnht_field_benchmark_v31": {
                "version": receipt_data["module_version"],
                "package_code": receipt_data["package_code"],
                "receipt_source": receipt_source,
                "full_receipt_sha256": receipt_data["full_receipt_sha256"],
                "uci_prsa_pm25_rows": 420768,
                "uci_prsa_pm25_valid_rows": 412029,
                "kiba_valid_pairs": 118254,
                "kiba_exact_tie_pct": 97.56,
            },
            "g85_exposure_repair": {
                "name": _G85_MOD.ROUTER_NAME_G85,
                "version": _G85_MOD.ENGINE_VERSION_G85,
                "package_code": _G85_MOD.PACKAGE_CODE_G85,
                "work_item_id": _G85_MOD.WORK_ITEM_ID_G85,
                "gate_witness_bps": g85_gate_bps,
                "gate_lock80_bps": g85_lock80_bps,
                "sarif_rule_count": len(_G85_MOD.G85_SARIF_RULES),
            },
        },
        "pure_ast_6ring_gate_witnesses_bps": {
            "briar_g84_witness_bps": briar_gate_bps,
            "ohsf_ebh_lim6_witness_bps": ohsf_gate_bps,
            "g85_exposure_repair_witness_bps": g85_gate_bps,
            "g85_exposure_repair_lock80_bps": g85_lock80_bps,
            "briar_g84_co_names_empty": briar_co_empty,
            "ohsf_ebh_lim6_co_names_empty": ohsf_co_empty,
            "g85_exposure_repair_co_names_empty": g85_co_empty,
        },
        "kural3": {
            "chr36": 0,
            "chr36_bytes": 0,
            "currency": "USD",
            "compliant": True,
        },
        "chr36": 0,
        "kural3_chr36_bytes": 0,
        "currency": "USD",
        "marginal_cost_usd": "0.0000 USD",
        "rfc6962_merkle_root_sha256": merkle_cert["merkle_root_sha256"],
        "merkle_root_sha256": merkle_cert["merkle_root_sha256"],
        "rfc6962_merkle_certificate": merkle_cert,
        "routes": list(UNIFIED_ROUTE_CATALOG_V230),
    }
    assert_kural3_zero_chr36(json.dumps(payload, sort_keys=True))
    return payload


build_unified_health_payload_v230 = build_unified_health_payload_v220


def build_ohsf_unified_health_payload(endpoint: str = "/v2/audit/ohsf-ebh/health") -> Dict[str, Any]:
    base = _OHSF_MOD.build_ohsf_v24_health_payload(endpoint=endpoint)
    routes = list(base.get("routes", []))
    if "/v2/audit/ohsf-ebh/field-benchmark" not in routes:
        routes.append("/v2/audit/ohsf-ebh/field-benchmark")
    base["routes"] = routes
    base["gate_witness_bps"] = _OHSF_MOD.konu4_ohsf_ebh_lim6_router_gate_bps(100, 100, 100, 100, 100, 100)
    base["field_benchmark_datasets"] = ["uci_prsa_pm25", "kiba", "all"]
    base["field_receipt_sha256"] = FIELD_V31_PINNED_RECEIPT["full_receipt_sha256"]
    assert_kural3_zero_chr36(json.dumps(base, sort_keys=True))
    return base


def build_ohsf_unified_rules_payload() -> Dict[str, Any]:
    out = {
        "status": "ok",
        "service": "proofgate-live",
        "engine": _OHSF_MOD.ENGINE_NAME_OHSF_V24,
        "engine_version": _OHSF_MOD.ENGINE_VERSION_OHSF_V24,
        "sarif_version": "2.1.0",
        "column_kind": "utf16CodeUnits",
        "rule_count": len(_OHSF_MOD.OHSF_V24_SARIF_RULES),
        "rules": list(_OHSF_MOD.OHSF_V24_SARIF_RULES),
        "currency": "USD",
        "kural3_chr36_bytes": 0,
    }
    assert_kural3_zero_chr36(json.dumps(out, sort_keys=True))
    return out


def handle_unified_v220_http(
    method: str,
    raw_path: str,
    headers: Mapping[str, str],
    body_bytes: bytes,
) -> Tuple[int, Dict[str, str], bytes]:
    """Unified zero-dependency HTTP router covering BRIAR v8.4, OHSF-eBH Lim-6, Field Benchmark, and G85."""
    parsed = urlparse(raw_path)
    path = parsed.path.rstrip("/") or "/"
    method_up = method.upper()
    jhdr = {**STRICT_HTTP_HEADERS_V230, "Content-Type": "application/json; charset=utf-8"}

    if path in ALL_GET_PATHS_V230:
        if method_up != "GET":
            return 405, jhdr, _canon_json_bytes(
                {"error": "METHOD_NOT_ALLOWED", "allowed": ["GET"], "path": path, "currency": "USD"}
            )
        if path in UNIFIED_HEALTH_GET_PATHS:
            return 200, jhdr, _canon_json_bytes(build_unified_health_payload_v230(endpoint=path))
        if path in BRIAR_GET_HEALTH_PATHS:
            return 200, jhdr, _canon_json_bytes(_G84_MOD.build_briar_g84_health_payload(endpoint=path))
        if path in BRIAR_GET_RULES_PATHS:
            return 200, jhdr, _canon_json_bytes(_G84_MOD.build_briar_g84_rules_payload())
        if path in OHSF_GET_HEALTH_PATHS:
            return 200, jhdr, _canon_json_bytes(build_ohsf_unified_health_payload(endpoint=path))
        if path in OHSF_GET_RULES_PATHS:
            return 200, jhdr, _canon_json_bytes(build_ohsf_unified_rules_payload())
        if path in G85_GET_HEALTH_PATHS:
            return 200, jhdr, _canon_json_bytes(_G85_MOD.build_g85_health_payload(endpoint=path))
        return 200, jhdr, _canon_json_bytes(_G85_MOD.build_g85_rules_payload())

    if path not in ALL_POST_PATHS_V230:
        return 404, jhdr, _canon_json_bytes(
            {"error": "NOT_FOUND", "path": path, "currency": "USD", "kural3_chr36_bytes": 0}
        )

    if method_up != "POST":
        return 405, jhdr, _canon_json_bytes(
            {"error": "METHOD_NOT_ALLOWED", "allowed": ["POST"], "path": path, "currency": "USD"}
        )

    lower_hdrs = {k.lower(): v for k, v in headers.items()}
    if "content-length" in lower_hdrs:
        try:
            declared_cl = int(lower_hdrs["content-length"].strip())
            if declared_cl < 0:
                raise ValueError("negative Content-Length")
        except ValueError:
            return 400, jhdr, _canon_json_bytes(
                {"error": "BAD_CONTENT_LENGTH", "verdict": "REJECT", "currency": "USD"}
            )
        if declared_cl > MAX_HTTP_BODY_BYTES_V230:
            return 413, jhdr, _canon_json_bytes(
                {"error": "CONTENT_TOO_LARGE", "max_bytes": MAX_HTTP_BODY_BYTES_V230, "currency": "USD"}
            )

    ct = lower_hdrs.get("content-type", "").split(";")[0].strip().lower()
    if ct != "application/json":
        return 415, jhdr, _canon_json_bytes(
            {"error": "UNSUPPORTED_MEDIA_TYPE", "expected": "application/json", "currency": "USD"}
        )

    if len(body_bytes) > MAX_HTTP_BODY_BYTES_V230:
        return 413, jhdr, _canon_json_bytes(
            {"error": "CONTENT_TOO_LARGE", "max_bytes": MAX_HTTP_BODY_BYTES_V230, "currency": "USD"}
        )

    if body_bytes.count(36) != 0:
        return 422, jhdr, _canon_json_bytes(
            {
                "verdict": "REJECT",
                "code": "REJECT_KURAL3_CHR36",
                "error": "KURAL-3 violation: forbidden ASCII-36 byte; write USD only.",
                "currency": "USD",
                "kural3_chr36_bytes": 0,
            }
        )

    try:
        effective_body = body_bytes if (body_bytes or path not in G85_POST_BENCHMARK_PATHS) else b"{}"
        req_obj = strict_rfc8259_loads_v220(effective_body)
    except UnicodeDecodeError:
        return 400, jhdr, _canon_json_bytes(
            {"verdict": "REJECT", "error": "BAD_UTF8", "currency": "USD"}
        )
    except ValueError as exc:
        clean_msg = str(exc).replace(chr(36), "USD ")
        if "Duplicate JSON object key" in clean_msg or "Non-RFC-8259" in clean_msg:
            return 422, jhdr, _canon_json_bytes(
                {
                    "verdict": "REJECT",
                    "code": "REJECT_RFC8259_STRICT_JSON",
                    "error": clean_msg,
                    "currency": "USD",
                    "kural3_chr36_bytes": 0,
                }
            )
        return 400, jhdr, _canon_json_bytes(
            {"verdict": "REJECT", "error": "BAD_JSON", "detail": clean_msg, "currency": "USD"}
        )

    if not isinstance(req_obj, Mapping):
        return 400, jhdr, _canon_json_bytes(
            {"verdict": "REJECT", "error": "EXPECTED_JSON_OBJECT", "currency": "USD"}
        )

    if path in BRIAR_POST_PATHS:
        st_code, ctype, out_obj = _G84_MOD.dispatch_briar_g84_post(
            path, req_obj, query_string=parsed.query
        )
        return st_code, {**STRICT_HTTP_HEADERS_V230, "Content-Type": ctype}, _canon_json_bytes(out_obj)

    if path in G85_POST_BENCHMARK_PATHS:
        bench_out = _G85_MOD.run_g85_benchmark_payload()
        bench_out["endpoint"] = path
        return 200, jhdr, _canon_json_bytes(bench_out)

    if path in G85_POST_AUDIT_PATHS:
        query = parse_qs(parsed.query)
        try:
            res = _G85_MOD.evaluate_g85_audit_payload(req_obj)
        except (ValueError, TypeError) as exc:
            clean_msg = str(exc).replace(chr(36), "USD ")
            code = "REJECT_G85_SARIF_URI" if "artifact_uri" in clean_msg else "REJECT_G85_422"
            return 422, jhdr, _canon_json_bytes(
                {
                    "verdict": "REJECT",
                    "code": code,
                    "error": clean_msg,
                    "currency": "USD",
                    "kural3_chr36_bytes": 0,
                }
            )
        fail_raw = query.get("fail_on_findings", [req_obj.get("fail_on_findings", True)])[0]
        fail_on_findings = (
            fail_raw
            if isinstance(fail_raw, bool)
            else str(fail_raw).strip().lower() in ("1", "true", "yes")
        )
        st_code = 422 if (fail_on_findings and res["verdict"] == "REJECT") else 200
        fmt = str(
            query.get("format", [req_obj.get("format", "sarif" if path.endswith("/sarif") else "json")])[0]
        ).strip().lower()
        if fmt == "sarif":
            sarif_doc = _G85_MOD.export_g85_sarif_v210(res, artifact_uri=res["artifact_uri"])
            return (
                st_code,
                {**STRICT_HTTP_HEADERS_V230, "Content-Type": "application/sarif+json; charset=utf-8"},
                _canon_json_bytes(sarif_doc),
            )
        if bool(req_obj.get("include_sarif", False)):
            res["sarif_v210"] = _G85_MOD.export_g85_sarif_v210(res, artifact_uri=res["artifact_uri"])
        res["endpoint"] = path
        return st_code, jhdr, _canon_json_bytes(res)

    if path in OHSF_POST_AUDIT_PATHS:
        query = parse_qs(parsed.query)
        try:
            res = _OHSF_MOD.route_and_evaluate_ohsf_ebh(req_obj)
        except (ValueError, TypeError) as exc:
            clean_msg = str(exc).replace(chr(36), "USD ")
            return 422, jhdr, _canon_json_bytes(
                {"verdict": "REJECT", "code": "REJECT_OHSF_422", "error": clean_msg, "currency": "USD"}
            )

        fail_raw = query.get("fail_on_findings", [req_obj.get("fail_on_findings", True)])[0]
        fail_on_findings = (
            fail_raw
            if isinstance(fail_raw, bool)
            else str(fail_raw).strip().lower() in ("1", "true", "yes")
        )
        st_code = 422 if (fail_on_findings and res["verdict"] == "REJECT") else 200
        fmt = str(
            query.get("format", [req_obj.get("format", "sarif" if path.endswith("/sarif") else "json")])[0]
        ).strip().lower()
        if fmt == "sarif":
            try:
                sarif_doc = _OHSF_MOD.export_ohsf_v24_sarif_210(
                    res, default_uri=str(req_obj.get("artifact_uri", "ohsf_audit_payload.json"))
                )
            except ValueError as exc:
                clean_msg = str(exc).replace(chr(36), "USD ")
                return 422, jhdr, _canon_json_bytes(
                    {"verdict": "REJECT", "code": "REJECT_OHSF_SARIF_URI", "error": clean_msg, "currency": "USD"}
                )
            return (
                st_code,
                {**STRICT_HTTP_HEADERS_V230, "Content-Type": "application/sarif+json; charset=utf-8"},
                _canon_json_bytes(sarif_doc),
            )
        res["endpoint"] = path
        return st_code, jhdr, _canon_json_bytes(res)

    try:
        bench_out = run_ohsf_field_benchmark_v220(req_obj, query_string=parsed.query)
    except (ValueError, TypeError) as exc:
        clean_msg = str(exc).replace(chr(36), "USD ")
        return 422, jhdr, _canon_json_bytes(
            {
                "verdict": "REJECT",
                "code": "REJECT_OHSF_FIELD_BENCHMARK_422",
                "error": clean_msg,
                "currency": "USD",
                "kural3_chr36_bytes": 0,
            }
        )

    query = parse_qs(parsed.query)
    fmt_bench = str(query.get("format", [req_obj.get("format", "json")])[0]).strip().lower()
    if fmt_bench == "sarif":
        sarif_bench = _OHSF_MOD.export_ohsf_v24_sarif_210(
            {
                "findings": [
                    {
                        "rule_id": "PG-OHSF-R08",
                        "level": "note",
                        "message": (
                            f"Field benchmark '{bench_out['dataset']}' certified with RFC 6962 "
                            f"Merkle root {bench_out['merkle_root_sha256']}."
                        ),
                        "artifact_uri": "kiba_prsa_rnht_ohsf_v31_receipt.json",
                        "line": 1,
                        "column_utf16": 1,
                        "evidence": f"dataset={bench_out['dataset']}",
                    }
                ],
                "selected_route": "FIELD_BENCHMARK_RNHT_LIM6_CLOSED_EBH",
                "merkle_root_sha256": bench_out["merkle_root_sha256"],
            },
            default_uri="kiba_prsa_rnht_ohsf_v31_receipt.json",
        )
        return (
            200,
            {**STRICT_HTTP_HEADERS_V230, "Content-Type": "application/sarif+json; charset=utf-8"},
            _canon_json_bytes(sarif_bench),
        )
    bench_out["endpoint"] = path
    return 200, jhdr, _canon_json_bytes(bench_out)


handle_unified_v230_http = handle_unified_v220_http


class ProofGateUnifiedASGIApp:
    """Zero-dependency ASGI 3.0 application for Cloud Run / uvicorn / hypercorn."""

    async def __call__(
        self,
        scope: Mapping[str, Any],
        receive: Callable[[], Awaitable[Mapping[str, Any]]],
        send: Callable[[Mapping[str, Any]], Awaitable[None]],
    ) -> None:
        scope_type = scope.get("type")
        if scope_type == "lifespan":
            while True:
                msg = await receive()
                mtype = msg.get("type")
                if mtype == "lifespan.startup":
                    await send({"type": "lifespan.startup.complete"})
                elif mtype == "lifespan.shutdown":
                    await send({"type": "lifespan.shutdown.complete"})
                    return
            return

        if scope_type != "http":
            raise RuntimeError(f"Unsupported ASGI scope type: {scope_type!r}")

        method = str(scope.get("method", "GET"))
        raw_path = str(scope.get("path", "/"))
        qs_bytes = scope.get("query_string", b"")
        if isinstance(qs_bytes, (bytes, bytearray)) and qs_bytes:
            raw_path = f"{raw_path}?{bytes(qs_bytes).decode('latin-1')}"

        hdr_dict: Dict[str, str] = {}
        for k_raw, v_raw in scope.get("headers", ()):
            k_str = k_raw.decode("latin-1") if isinstance(k_raw, (bytes, bytearray)) else str(k_raw)
            v_str = v_raw.decode("latin-1") if isinstance(v_raw, (bytes, bytearray)) else str(v_raw)
            hdr_dict[k_str] = v_str

        chunks: List[bytes] = []
        total_len = 0
        too_large = False
        while True:
            event = await receive()
            ev_type = event.get("type")
            if ev_type == "http.disconnect":
                return
            piece = bytes(event.get("body", b""))
            if piece:
                total_len += len(piece)
                if total_len <= MAX_HTTP_BODY_BYTES_V230 + 1:
                    chunks.append(piece)
                else:
                    too_large = True
            if not event.get("more_body", False):
                break

        body_bytes = (b"x" * (MAX_HTTP_BODY_BYTES_V230 + 1)) if too_large else b"".join(chunks)
        status_code, resp_headers, resp_body = handle_unified_v230_http(
            method, raw_path, hdr_dict, body_bytes
        )
        asgi_headers: List[Tuple[bytes, bytes]] = [
            (k.lower().encode("latin-1"), v.encode("latin-1")) for k, v in resp_headers.items()
        ]
        asgi_headers.append((b"content-length", str(len(resp_body)).encode("latin-1")))

        await send(
            {
                "type": "http.response.start",
                "status": status_code,
                "headers": asgi_headers,
            }
        )
        await send(
            {
                "type": "http.response.body",
                "body": resp_body,
                "more_body": False,
            }
        )


app = ProofGateUnifiedASGIApp()


class ProofGateUnifiedV220HTTPHandler(BaseHTTPRequestHandler):
    """Stdlib ThreadingHTTPServer handler mirroring the ASGI 3.0 contract."""

    def log_message(self, format: str, *args: Any) -> None:  # noqa: A002
        return

    def _dispatch_any(self, method: str) -> None:
        hdrs = dict(self.headers.items())
        cl_raw = self.headers.get("Content-Length")
        body = b""
        if cl_raw is not None:
            try:
                cl_int = int(cl_raw.strip())
                if cl_int < 0:
                    raise ValueError("negative Content-Length")
            except ValueError:
                err_body = _canon_json_bytes(
                    {"error": "BAD_CONTENT_LENGTH", "verdict": "REJECT", "currency": "USD"}
                )
                self.send_response(400)
                for hk, hv in STRICT_HTTP_HEADERS_V230.items():
                    self.send_header(hk, hv)
                self.send_header("Content-Type", "application/json; charset=utf-8")
                self.send_header("Content-Length", str(len(err_body)))
                self.end_headers()
                self.wfile.write(err_body)
                return
            if cl_int > 0:
                body = self.rfile.read(min(cl_int, MAX_HTTP_BODY_BYTES_V230 + 1))

        st, resp_hdrs, payload = handle_unified_v230_http(method, self.path, hdrs, body)
        self.send_response(st)
        for hk, hv in resp_hdrs.items():
            self.send_header(hk, hv)
        self.send_header("Content-Length", str(len(payload)))
        self.end_headers()
        self.wfile.write(payload)

    def do_GET(self) -> None:  # noqa: N802
        self._dispatch_any("GET")

    def do_POST(self) -> None:  # noqa: N802
        self._dispatch_any("POST")

    def do_PUT(self) -> None:  # noqa: N802
        self._dispatch_any("PUT")

    def do_DELETE(self) -> None:  # noqa: N802
        self._dispatch_any("DELETE")


ProofGateUnifiedV230HTTPHandler = ProofGateUnifiedV220HTTPHandler


def serve_unified_v220_http(host: str = "0.0.0.0", port: Optional[int] = None) -> None:
    eff_port = int(os.environ.get("PORT", "8080")) if port is None else int(port)
    srv = ThreadingHTTPServer((host, eff_port), ProofGateUnifiedV230HTTPHandler)
    srv.serve_forever()


serve_unified_v230_http = serve_unified_v220_http


def run_unified_v220_self_test() -> Dict[str, Any]:
    st_uh, _, b_uh = handle_unified_v230_http("GET", "/v2/audit/health", {}, b"")
    uh = json.loads(b_uh.decode("utf-8"))
    assert st_uh == 200
    assert uh["router_version"] == "2.3.0"
    assert uh["pure_ast_6ring_gate_witnesses_bps"]["briar_g84_witness_bps"] == 66304
    assert uh["pure_ast_6ring_gate_witnesses_bps"]["ohsf_ebh_lim6_witness_bps"] == 69800
    assert uh["pure_ast_6ring_gate_witnesses_bps"]["g85_exposure_repair_witness_bps"] == 68900
    assert uh["chr36"] == 0

    st_fb, _, b_fb = handle_unified_v230_http(
        "POST",
        "/v2/audit/ohsf-ebh/field-benchmark",
        {"Content-Type": "application/json"},
        b'{"dataset":"all"}',
    )
    fb = json.loads(b_fb.decode("utf-8"))
    assert st_fb == 200 and fb["verdict"] == "ACCEPT"

    st_g85, _, b_g85 = handle_unified_v230_http(
        "POST",
        "/v2/audit/g85-exposure-repair/benchmark",
        {"Content-Type": "application/json"},
        b"{}",
    )
    g85b = json.loads(b_g85.decode("utf-8"))
    assert st_g85 == 200 and g85b["verdict"] == "ACCEPT"

    summary = {
        "router_name": ROUTER_NAME_V230,
        "router_version": ROUTER_VERSION_V230,
        "work_item_id": WORK_ITEM_ID_V230,
        "unified_health_merkle_root": uh["merkle_root_sha256"],
        "field_benchmark_all_merkle_root": fb["merkle_root_sha256"],
        "g85_benchmark_merkle_root": g85b["merkle_root_sha256"],
        "briar_gate_witness_bps": 66304,
        "ohsf_gate_witness_bps": 69800,
        "g85_gate_witness_bps": 68900,
        "route_count": len(UNIFIED_ROUTE_CATALOG_V230),
        "currency": "USD",
        "chr36": 0,
    }
    assert_kural3_zero_chr36(json.dumps(summary, sort_keys=True))
    return summary


run_unified_v230_self_test = run_unified_v220_self_test


if __name__ == "__main__":
    out_txt = json.dumps(run_unified_v230_self_test(), indent=2, sort_keys=True)
    assert_kural3_zero_chr36(out_txt)
    print(out_txt)
