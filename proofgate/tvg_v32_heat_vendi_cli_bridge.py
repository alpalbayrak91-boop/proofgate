# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""ProofGate Standalone-Safe CLI & Cloud Run /v2/tvg-audit + /v2/heat-vendi-audit Bridge.
Fixes PG-CLI-STANDALONE-D3 and wires live_v2_tvg_server Cloud Run / FastAPI adapters.
Zero external dependencies, zero ASCII-36 bytes (USD only, KURAL-3).
"""
from __future__ import annotations

import pathlib
import sys
from typing import Any, Dict, Mapping, Optional

from .live_v2_tvg_server import (
    build_v2_tvg_health_payload,
    build_v2_tvg_heat_fastapi_app,
    build_v2_tvg_heat_fastapi_router,
    create_v2_tvg_http_server,
    handle_v2_tvg_cloudrun_http,
    serve_proofgate_v2_tvg_cloudrun,
)
from .tvg_v33_wl_eqnorm_qvs_gate import (
    EqNormAstCanonicalizerV33,
    HeatKernelQualityWeightedVendiV33,
    WeisfeilerLehmanAstKernelV33,
    assert_kural3_zero_chr36,
    audit_heat_vendi_v33_standalone,
    audit_tvg_v33_bundle,
    build_trt_775e62b6_eqnorm_manifest,
    export_heat_vendi_v33_sarif_v210,
    export_tvg_v33_sarif_v210,
    konu4_tvg_v33_cloudrun_sync_gate_bps,
    konu4_tvg_v33_wl_eqnorm_qvs_gate_bps,
    run_v32_vs_v33_ablation_benchmark,
    sanitize_tvg_v33_sarif_uri,
    verify_psd_similarity_matrix_or_422,
    verify_zero_dunder_cloudrun_sync_gate_v331,
)


def _try_load_legacy_v32_router() -> Optional[Any]:
    cand_root = pathlib.Path(__file__).resolve().parents[3]
    legacy_mod = cand_root / "vitrin" / "proofgate_tvg_v32_defuse_cli_audit_bridge.py"
    if not legacy_mod.is_file():
        return None
    if str(cand_root) not in sys.path:
        sys.path.insert(0, str(cand_root))
    try:
        from vitrin.proofgate_tvg_v32_defuse_cli_audit_bridge import ProofGateV2TvgHeatAuditRouter  # type: ignore
        return ProofGateV2TvgHeatAuditRouter
    except Exception:
        return None


def run_cli_tvg_audit_dispatch(
    payload: Optional[Mapping[str, Any]] = None,
    *,
    engine: str = "v33",
    non_psd_demo: bool = False,
    fail_on_sybil: bool = False,
    select_top_k: int = 8,
    min_vendi_vs1: float = 3.0,
) -> Dict[str, Any]:
    if engine == "v32":
        legacy_router = _try_load_legacy_v32_router()
        if legacy_router is not None:
            if non_psd_demo:
                hollow = [
                    [1.0, 0.9, 0.9],
                    [0.9, 1.0, 0.0],
                    [0.9, 0.0, 1.0],
                ]
                return legacy_router.handle_post_v2_tvg_audit(
                    {"similarity_matrix": hollow, "names": ["n0", "n1", "n2"], "demands": [0.9, 0.9, 0.9]}
                )
            return legacy_router.handle_post_v2_tvg_audit(payload or {})
    return audit_tvg_v33_bundle(
        payload,
        non_psd_demo=non_psd_demo,
        fail_on_sybil=fail_on_sybil,
        select_top_k=select_top_k,
        min_vendi_vs1=min_vendi_vs1,
    )


def run_cli_heat_vendi_audit_dispatch(
    payload: Optional[Mapping[str, Any]] = None,
    *,
    engine: str = "v33",
) -> Dict[str, Any]:
    if engine == "v32":
        legacy_router = _try_load_legacy_v32_router()
        if legacy_router is not None:
            return legacy_router.handle_post_v2_heat_vendi_audit(payload or {"pbt_trials": 400})
    return audit_heat_vendi_v33_standalone(payload)


__all__ = [
    "EqNormAstCanonicalizerV33",
    "HeatKernelQualityWeightedVendiV33",
    "WeisfeilerLehmanAstKernelV33",
    "assert_kural3_zero_chr36",
    "audit_heat_vendi_v33_standalone",
    "audit_tvg_v33_bundle",
    "build_trt_775e62b6_eqnorm_manifest",
    "build_v2_tvg_health_payload",
    "build_v2_tvg_heat_fastapi_app",
    "build_v2_tvg_heat_fastapi_router",
    "create_v2_tvg_http_server",
    "export_heat_vendi_v33_sarif_v210",
    "export_tvg_v33_sarif_v210",
    "handle_v2_tvg_cloudrun_http",
    "konu4_tvg_v33_cloudrun_sync_gate_bps",
    "konu4_tvg_v33_wl_eqnorm_qvs_gate_bps",
    "run_cli_heat_vendi_audit_dispatch",
    "run_cli_tvg_audit_dispatch",
    "run_v32_vs_v33_ablation_benchmark",
    "sanitize_tvg_v33_sarif_uri",
    "serve_proofgate_v2_tvg_cloudrun",
    "verify_psd_similarity_matrix_or_422",
    "verify_zero_dunder_cloudrun_sync_gate_v331",
]
