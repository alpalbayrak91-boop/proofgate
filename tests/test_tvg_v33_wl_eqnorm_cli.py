#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Zero-dependency unittest & pytest regression suite for ProofGate TVG v3.3 WL-EqNorm + Heat-qVS CLI.

Closes FLEX-202611291804-6CCD7E: runs cleanly under stdlib
`python -W error::DeprecationWarning -m unittest discover -s tests -v`
with zero pytest import dependency and zero ASCII-36 bytes (USD only).
"""
from __future__ import annotations

import contextlib
import io
import json
import pathlib
import tempfile
from typing import Any
import unittest
from unittest import mock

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


class TestTvgV33AndHeatVendiCli(unittest.TestCase):
    def test_01_kural3_zero_chr36_across_v33_modules(self) -> None:
        pkg_dir = pathlib.Path(bridge.__file__).resolve().parent
        for fname in ("tvg_v33_wl_eqnorm_qvs_gate.py", "tvg_v32_heat_vendi_cli_bridge.py", "cli.py"):
            raw = (pkg_dir / fname).read_text(encoding="utf-8")
            assert_kural3_zero_chr36(raw)

    def test_02_v32_bilinear_determinant_collision_fixed_in_v33(self) -> None:
        ab = run_v32_vs_v33_ablation_benchmark()
        bi = ab["bilinear_4forms"]
        self.assertEqual(bi["v32_false_positive_pairs_of_6"], 6)
        self.assertEqual(bi["v32_max_pairwise_sim"], 1.0)
        self.assertEqual(bi["v32_distinct_multiset_hashes"], 1)
        self.assertEqual(bi["v33_false_positive_pairs_of_6"], 0)
        self.assertEqual(bi["v33_distinct_wl3_hashes"], 4)
        self.assertLess(bi["v33_det2_vs_cross_wl3_cosine"], 0.40)
        self.assertLess(bi["v33_max_pairwise_wl3_cosine"], 0.70)

    def test_03_six_algebraic_relational_ssa_clones_exact_recall(self) -> None:
        ab = run_v32_vs_v33_ablation_benchmark()
        cam = ab["camouflage_6clones"]
        self.assertEqual(cam["raw_unparse_sha_hits_of_6"], 0)
        self.assertEqual(cam["v32_canon_sha_hits_of_6"], 0)
        self.assertLess(cam["v32_sim_hits_at_085_of_6"], 6)
        self.assertLess(cam["per_clone"]["sybil_c3_augassign_split"]["v32_ruzicka"], 0.75)
        self.assertLess(cam["per_clone"]["sybil_c6_deadarg_shift_combo"]["v32_ruzicka"], 0.65)
        self.assertEqual(cam["v33_eqnorm_sha_hits_of_6"], 6)
        self.assertEqual(cam["v33_wl3_hits_at_085_of_6"], 6)
        for row in cam["per_clone"].values():
            self.assertTrue(row["v33_sha_match"])
            self.assertEqual(row["v33_wl3_cosine"], 1.0)

    def test_04_positional_param_order_non_collision(self) -> None:
        f_xy = "def f(x, y):\n    return x - 2 * y\n"
        g_yx = "def g(x, y):\n    return 2 * x - y\n"
        fp_f = WeisfeilerLehmanAstKernelV33.triple_tier_fingerprint(f_xy)
        fp_g = WeisfeilerLehmanAstKernelV33.triple_tier_fingerprint(g_yx)
        self.assertNotEqual(fp_f["tier2_eqnorm_unparse_sha256"], fp_g["tier2_eqnorm_unparse_sha256"])
        self.assertNotEqual(fp_f["tier3_wl3_subtree_sha256"], fp_g["tier3_wl3_subtree_sha256"])
        sim = WeisfeilerLehmanAstKernelV33.cosine_similarity(
            WeisfeilerLehmanAstKernelV33.wl_feature_map(fp_f["canonical_unparse"]),
            WeisfeilerLehmanAstKernelV33.wl_feature_map(fp_g["canonical_unparse"]),
        )
        self.assertLess(sim, 0.70)

    def test_05_psd_wl_gram_and_422_non_psd_rejection(self) -> None:
        ok_res = audit_tvg_v33_bundle()
        self.assertEqual(ok_res["http_status"], 200)
        self.assertTrue(ok_res["psd_audit"]["psd_valid"])
        self.assertGreaterEqual(ok_res["psd_audit"]["min_eigenvalue"], -1e-7)

        bad_res = audit_tvg_v33_bundle(non_psd_demo=True)
        self.assertEqual(bad_res["http_status"], 422)
        self.assertEqual(bad_res["verdict"], "REJECT")
        self.assertEqual(bad_res["primary_code"], "REJECT_NON_PSD_422")
        self.assertLess(bad_res["psd_audit"]["min_eigenvalue"], -0.25)

    def test_06_heat_kernel_derivatives_match_central_finite_difference(self) -> None:
        eigs = [0.0, 0.25, 0.70, 1.15, 1.65, 2.0]
        t0 = 0.85
        eps = 1e-6
        st0 = HeatKernelQualityWeightedVendiV33.evaluate_heat_spectrum(eigs, t0)
        stp = HeatKernelQualityWeightedVendiV33.evaluate_heat_spectrum(eigs, t0 + eps)
        stm = HeatKernelQualityWeightedVendiV33.evaluate_heat_spectrum(eigs, t0 - eps)
        fd_d1 = (stp["d1_shannon"] - stm["d1_shannon"]) / (2.0 * eps)
        fd_d2 = (stp["d2_collision"] - stm["d2_collision"]) / (2.0 * eps)
        self.assertLess(abs(st0["d1_dt"] - fd_d1), 1e-8)
        self.assertLess(abs(st0["d2_dt"] - fd_d2), 1e-8)

    def test_07_quality_weighted_vendi_and_alpess_blg_bf595dac_selection(self) -> None:
        res = audit_tvg_v33_bundle(select_top_k=9)
        sel = res["creativedc_qvs_subset"]
        self.assertEqual(len(res["sybil_flagged"]), 6)
        self.assertNotIn("cross_diff_ab_cd", res["sybil_flagged"])
        self.assertIn("alpess_cliff_50km_buggy", res["rejected_low_quality"])
        self.assertNotIn("alpess_cliff_50km_buggy", sel["selected_names"])
        self.assertIn("alpess_veron_cont_50km", sel["selected_names"])
        self.assertIn("det2_2x2", sel["selected_names"])
        self.assertIn("cross_diff_ab_cd", sel["selected_names"])
        self.assertGreaterEqual(sel["selected_wl_vs1"], 5.0)
        self.assertGreaterEqual(sel["selected_mean_quality"], 0.95)

    def test_08_zero_dunder_5ring_supermodular_gate_bytecode_and_hessian(self) -> None:
        rep = verify_zero_dunder_supermodular_gate_v33(pbt_trials=400)
        self.assertTrue(rep["co_names_empty"])
        self.assertEqual(rep["lock80_bps"], 18600)
        self.assertEqual(rep["canonical_witness_bps"], 36260)
        self.assertEqual(konu4_tvg_v33_wl_eqnorm_qvs_gate_bps(False, 1, 80, 80, 80), -30000)

    def test_09_standalone_bridge_without_parents3_vitrin(self) -> None:
        with mock.patch.object(bridge, "_try_load_legacy_v32_router", return_value=None):
            tvg_res = bridge.run_cli_tvg_audit_dispatch(engine="v32")
            self.assertEqual(tvg_res["http_status"], 200)
            self.assertEqual(tvg_res["verdict"], "ACCEPT")
            hv_res = bridge.run_cli_heat_vendi_audit_dispatch(engine="v32")
            self.assertEqual(hv_res["http_status"], 200)
            self.assertEqual(hv_res["verdict"], "ACCEPT")

    def test_10_cli_tvg_and_heat_vendi_audit_modes(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            sarif_file = pathlib.Path(td) / "tvg_v33.sarif.json"
            buf_ok = io.StringIO()
            with contextlib.redirect_stdout(buf_ok):
                rc_ok = cli.main(["tvg-audit", "--self-test", "--sarif-out", str(sarif_file), "--format", "json"])
            out_ok = buf_ok.getvalue()
            self.assertEqual(rc_ok, 0)
            assert_kural3_zero_chr36(out_ok)
            parsed = json.loads(out_ok)
            self.assertEqual(parsed["verdict"], "ACCEPT")
            self.assertTrue(sarif_file.is_file())
            self.assertEqual(json.loads(sarif_file.read_text(encoding="utf-8"))["version"], "2.1.0")

            buf_junit = io.StringIO()
            with contextlib.redirect_stdout(buf_junit):
                rc_junit = cli.main(["tvg-audit", "--self-test", "--format", "junit"])
            self.assertEqual(rc_junit, 0)
            self.assertIn("<testsuite", buf_junit.getvalue())

            buf_bad = io.StringIO()
            with contextlib.redirect_stdout(buf_bad):
                rc_bad = cli.main(["tvg-audit", "--non-psd-demo", "--format", "sarif"])
            out_bad = buf_bad.getvalue()
            self.assertEqual(rc_bad, 1)
            assert_kural3_zero_chr36(out_bad)
            self.assertIn("PG-TVG33-NON-PSD-422", out_bad)

            buf_hv = io.StringIO()
            with contextlib.redirect_stdout(buf_hv):
                rc_hv = cli.main(["heat-vendi-audit", "--self-test", "--format", "json"])
            out_hv = buf_hv.getvalue()
            self.assertEqual(rc_hv, 0)
            assert_kural3_zero_chr36(out_hv)
            obj_hv = json.loads(out_hv)
            self.assertEqual(obj_hv["verdict"], "ACCEPT")
            self.assertEqual(obj_hv["live_gate_score_bps"], 36260)

            buf_hv_sarif = io.StringIO()
            with contextlib.redirect_stdout(buf_hv_sarif):
                rc_hv_sarif = cli.main(["heat-vendi-audit", "--self-test", "--format", "sarif"])
            self.assertEqual(rc_hv_sarif, 0)
            self.assertEqual(json.loads(buf_hv_sarif.getvalue())["version"], "2.1.0")

    def test_11_cli_tvg_audit_custom_json_and_strict_duplicate_key_reject(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp_dir = pathlib.Path(td)
            good_p = tmp_dir / "cands.json"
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
            buf1 = io.StringIO()
            with contextlib.redirect_stdout(buf1):
                self.assertEqual(cli.main(["tvg-audit", str(good_p)]), 0)

            dup_p = tmp_dir / "dup.json"
            dup_p.write_text('{"select_top_k": 2, "select_top_k": 3}', encoding="utf-8")
            buf2 = io.StringIO()
            with contextlib.redirect_stdout(buf2):
                self.assertEqual(cli.main(["tvg-audit", str(dup_p)]), 1)
            err_out: Any = json.loads(buf2.getvalue())
            self.assertEqual(err_out["primary_code"], "REJECT_STRICT_JSON_PARSE")


if __name__ == "__main__":
    unittest.main()
