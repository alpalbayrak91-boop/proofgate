# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""ProofGate Standalone-Safe CLI & Cloud Run /v2/tvg-audit + /v2/heat-vendi-audit Bridge.
Fixes PG-CLI-STANDALONE-D3: eliminates unconditional out-of-repo parents[3]/vitrin
import crash so standalone pip install . / Docker builds work with zero external paths,
while preserving optional v3.2 workspace compatibility alongside default TVG v3.3 WL-EqNorm.
Zero external dependencies, zero ASCII-36 bytes (USD only, KURAL-3).
"""
from __future__ import annotations

import pathlib
import sys
from typing import Any, Dict, Mapping, Optional

from .tvg_v33_wl_eqnorm_qvs_gate import (
    EqNormAstCanonicalizerV33,
    HeatKernelQualityWeightedVendiV33,
    WeisfeilerLehmanAstKernelV33,
    assert_kural3_zero_chr36,
    audit_heat_vendi_v33_standalone,
    audit_tvg_v33_bundle,
    export_tvg_v33_sarif_v210,
    konu4_tvg_v33_wl_eqnorm_qvs_gate_bps,
    run_v32_vs_v33_ablation_benchmark,
    verify_psd_similarity_matrix_or_422,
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
                    [0.9, 0.9, 0.0],  # intentional asymmetric or hollow check normalized below
                ]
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
    "export_tvg_v33_sarif_v210",
    "konu4_tvg_v33_wl_eqnorm_qvs_gate_bps",
    "run_cli_heat_vendi_audit_dispatch",
    "run_cli_tvg_audit_dispatch",
    "run_v32_vs_v33_ablation_benchmark",
    "verify_psd_similarity_matrix_or_422",
]
