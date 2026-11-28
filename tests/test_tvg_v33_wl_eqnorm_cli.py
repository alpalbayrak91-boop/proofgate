# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Pytest regression suite for ProofGate TVG v3.3 WL-EqNorm + Heat-qVS + Standalone CLI."""
from __future__ import annotations

import json
import pathlib
from typing import Any

import pytest

from proofgate import cli
from proofgate import tvg_v32_heat_vendi_cli_bridge as bridge
from proofgate.tvg_v33_wl_eqnorm_qvs_gate import (
    HeatKernelQualityWeightedVendiV33,
    WeisfeilerLehmanAstKernelV33,
    assert_kural3_zero_chr36,
    audit_heat_vendi_v33_standalone,
    audit_tvg_v33_bundle,
    konu4_tvg_v33_wl_eqnorm_qvs_gate_bps,
    run_v32_vs_v33_ablation_benchmark,
    verify_zero_dunder_supermodular_gate_v33,
)


def test_kural3_zero_chr36_across_v33_modules() -> None:
    pkg_dir = pathlib.Path(bridge.__file__).resolve().parent
    for fname in ("tvg_v33_wl_eqnorm_qvs_gate.py", "tvg_v32_heat_vendi_cli_bridge.py", "cli.py"):
        raw = (pkg_dir / fname).read_text(encoding="utf-8")
        assert_kural3_zero_chr36(raw)


def test_v32_bilinear_determinant_collision_fixed_in_v33() -> None:
    ab = run_v32_vs_v33_ablation_benchmark()
    bi = ab["bilinear_4forms"]
    assert bi["v32_false_positive_pairs_of_6"] == 6
    assert bi["v32_max_pairwise_sim"] == 1.0
    assert bi["v32_distinct_multiset_hashes"] == 1
    assert bi["v33_false_positive_pairs_of_6"] == 0
    assert bi["v33_distinct_wl3_hashes"] == 4
    assert bi["v33_det2_vs_cross_wl3_cosine"] < 0.40
    assert bi["v33_max_pairwise_wl3_cosine"] < 0.70


def test_six_algebraic_relational_ssa_clones_exact_recall() -> None:
    ab = run_v32_vs_v33_ablation_benchmark()
    cam = ab["camouflage_6clones"]
    assert cam["raw_unparse_sha_hits_of_6"] == 0
    assert cam["v32_canon_sha_hits_of_6"] == 0
    assert cam["v32_sim_hits_at_085_of_6"] < 6
    assert cam["per_clone"]["sybil_c3_augassign_split"]["v32_ruzicka"] < 0.75
    assert cam["per_clone"]["sybil_c6_deadarg_shift_combo"]["v32_ruzicka"] < 0.65
    assert cam["v33_eqnorm_sha_hits_of_6"] == 6
    assert cam["v33_wl3_hits_at_085_of_6"] == 6
    for row in cam["per_clone"].values():
        assert row["v33_sha_match"] is True
        assert row["v33_wl3_cosine"] == 1.0


def test_positional_param_order_non_collision() -> None:
    f_xy = "def f(x, y):\n    return x - 2 * y\n"
    g_yx = "def g(x, y):\n    return 2 * x - y\n"
    fp_f = WeisfeilerLehmanAstKernelV33.triple_tier_fingerprint(f_xy)
    fp_g = WeisfeilerLehmanAstKernelV33.triple_tier_fingerprint(g_yx)
    assert fp_f["tier2_eqnorm_unparse_sha256"] != fp_g["tier2_eqnorm_unparse_sha256"]
    assert fp_f["tier3_wl3_subtree_sha256"] != fp_g["tier3_wl3_subtree_sha256"]
    sim = WeisfeilerLehmanAstKernelV33.cosine_similarity(
        WeisfeilerLehmanAstKernelV33.wl_feature_map(fp_f["canonical_unparse"]),
        WeisfeilerLehmanAstKernelV33.wl_feature_map(fp_g["canonical_unparse"]),
    )
    assert sim < 0.70


def test_psd_wl_gram_and_422_non_psd_rejection() -> None:
    ok_res = audit_tvg_v33_bundle()
    assert ok_res["http_status"] == 200
    assert ok_res["psd_audit"]["psd_valid"] is True
    assert ok_res["psd_audit"]["min_eigenvalue"] >= -1e-7

    bad_res = audit_tvg_v33_bundle(non_psd_demo=True)
    assert bad_res["http_status"] == 422
    assert bad_res["verdict"] == "REJECT"
    assert bad_res["primary_code"] == "REJECT_NON_PSD_422"
    assert bad_res["psd_audit"]["min_eigenvalue"] < -0.25


def test_heat_kernel_derivatives_match_central_finite_difference() -> None:
    eigs = [0.0, 0.25, 0.70, 1.15, 1.65, 2.0]
    t0 = 0.85
    eps = 1e-6
    st0 = HeatKernelQualityWeightedVendiV33.evaluate_heat_spectrum(eigs, t0)
    stp = HeatKernelQualityWeightedVendiV33.evaluate_heat_spectrum(eigs, t0 + eps)
    stm = HeatKernelQualityWeightedVendiV33.evaluate_heat_spectrum(eigs, t0 - eps)
    fd_d1 = (stp["d1_shannon"] - stm["d1_shannon"]) / (2.0 * eps)
    fd_d2 = (stp["d2_collision"] - stm["d2_collision"]) / (2.0 * eps)
    assert abs(st0["d1_dt"] - fd_d1) < 1e-8
    assert abs(st0["d2_dt"] - fd_d2) < 1e-8


def test_quality_weighted_vendi_and_alpess_blg_bf595dac_selection() -> None:
    res = audit_tvg_v33_bundle(select_top_k=9)
    sel = res["creativedc_qvs_subset"]
    assert len(res["sybil_flagged"]) == 6
    assert "cross_diff_ab_cd" not in res["sybil_flagged"]
    assert "alpess_cliff_50km_buggy" in res["rejected_low_quality"]
    assert "alpess_cliff_50km_buggy" not in sel["selected_names"]
    assert "alpess_veron_cont_50km" in sel["selected_names"]
    assert "det2_2x2" in sel["selected_names"]
    assert "cross_diff_ab_cd" in sel["selected_names"]
    assert sel["selected_wl_vs1"] >= 5.0
    assert sel["selected_mean_quality"] >= 0.95


def test_zero_dunder_5ring_supermodular_gate_bytecode_and_hessian() -> None:
    rep = verify_zero_dunder_supermodular_gate_v33(pbt_trials=400)
    assert rep["co_names_empty"] is True
    assert rep["lock80_bps"] == 18600
    assert rep["canonical_witness_bps"] == 36260
    assert konu4_tvg_v33_wl_eqnorm_qvs_gate_bps(False, 1, 80, 80, 80) == -30000


def test_standalone_bridge_without_parents3_vitrin(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(bridge, "_try_load_legacy_v32_router", lambda: None)
    tvg_res = bridge.run_cli_tvg_audit_dispatch(engine="v32")
    assert tvg_res["http_status"] == 200
    assert tvg_res["verdict"] == "ACCEPT"
    hv_res = bridge.run_cli_heat_vendi_audit_dispatch(engine="v32")
    assert hv_res["http_status"] == 200
    assert hv_res["verdict"] == "ACCEPT"


def test_cli_tvg_audit_modes(capsys: pytest.CaptureFixture[str], tmp_path: pathlib.Path) -> None:
    sarif_file = tmp_path / "tvg_v33.sarif.json"
    rc_ok = cli.main(["tvg-audit", "--self-test", "--sarif-out", str(sarif_file), "--format", "json"])
    out_ok = capsys.readouterr().out
    assert rc_ok == 0
    assert_kural3_zero_chr36(out_ok)
    parsed = json.loads(out_ok)
    assert parsed["verdict"] == "ACCEPT"
    assert sarif_file.is_file()
    assert json.loads(sarif_file.read_text(encoding="utf-8"))["version"] == "2.1.0"

    rc_junit = cli.main(["tvg-audit", "--self-test", "--format", "junit"])
    out_junit = capsys.readouterr().out
    assert rc_junit == 0
    assert "<testsuite" in out_junit

    rc_bad = cli.main(["tvg-audit", "--non-psd-demo", "--format", "sarif"])
    out_bad = capsys.readouterr().out
    assert rc_bad == 1
    assert_kural3_zero_chr36(out_bad)
    assert "PG-TVG33-NON-PSD-422" in out_bad


def test_cli_heat_vendi_audit_modes(capsys: pytest.CaptureFixture[str]) -> None:
    rc_hv = cli.main(["heat-vendi-audit", "--self-test", "--format", "json"])
    out_hv = capsys.readouterr().out
    assert rc_hv == 0
    assert_kural3_zero_chr36(out_hv)
    obj_hv = json.loads(out_hv)
    assert obj_hv["verdict"] == "ACCEPT"
    assert obj_hv["live_gate_score_bps"] == 36260

    rc_sarif = cli.main(["heat-vendi-audit", "--self-test", "--format", "sarif"])
    out_sarif = capsys.readouterr().out
    assert rc_sarif == 0
    assert json.loads(out_sarif)["version"] == "2.1.0"


def test_cli_tvg_audit_custom_json_and_strict_duplicate_key_reject(
    capsys: pytest.CaptureFixture[str], tmp_path: pathlib.Path
) -> None:
    good_p = tmp_path / "cands.json"
    good_p.write_text(
        json.dumps(
            {
                "candidates": [
                    {"name": "op_a", "source": "def a(x, y): return x * y + 1", "quality": 0.95},
                    {"name": "op_b", "source": "def b(x, y): return x - y * 3", "quality": 0.92},
                ],
                "select_top_k": 2,
            }
        ),
        encoding="utf-8",
    )
    assert cli.main(["tvg-audit", str(good_p)]) == 0
    _ = capsys.readouterr()

    dup_p = tmp_path / "dup.json"
    dup_p.write_text('{"select_top_k": 2, "select_top_k": 3}', encoding="utf-8")
    assert cli.main(["tvg-audit", str(dup_p)]) == 1
    err_out: Any = json.loads(capsys.readouterr().out)
    assert err_out["primary_code"] == "REJECT_STRICT_JSON_PARSE"
