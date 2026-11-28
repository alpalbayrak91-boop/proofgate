#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Unit and property-based tests for `vitrin/proofgate_heat_vendi_peak_time_gate.py`
(`IS-AMULAYI-596C98`, `KONU-4-ONCU-ARGE-VITRIN`, 0 ASCII-36 bytes, USD only).
"""
from __future__ import annotations

import json
import pathlib
import sys
import unittest

_ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(_ROOT) not in sys.path:
    sys.path.insert(0, str(_ROOT))

from vitrin.proofgate_heat_vendi_peak_time_gate import (  # noqa: E402
    GATE_SOURCE,
    HeatKernelVendiAnalyzer,
    SHOWCASE_12_AST_OPERATORS,
    assert_kural3_zero_chr36,
    build_canonical_graph_laplacian_spectra_n8_and_n16,
    export_sarif_report,
    konu4_heat_vendi_peak_time_gate_bps,
    run_full_is_amulayi_596c98_verification,
    run_konu4_ast_showcase_and_stealth_sybil_heat_benchmark,
    run_trt775e62b6_dualtier_ast_hash_benchmark,
    verify_pure_ast_and_zero_dunder_gate,
)


class TestProofGateHeatVendiPeakTimeGate(unittest.TestCase):
    def test_01_kural3_zero_chr36_across_sources(self) -> None:
        mod_path = _ROOT / "vitrin" / "proofgate_heat_vendi_peak_time_gate.py"
        this_path = pathlib.Path(__file__).resolve()
        lean_path = _ROOT / "formal" / "ProofGateHeatVendiPeakTimeSoundness.lean"
        self.assertEqual(mod_path.read_bytes().count(36), 0)
        self.assertEqual(this_path.read_bytes().count(36), 0)
        if lean_path.exists():
            self.assertEqual(lean_path.read_bytes().count(36), 0)
        assert_kural3_zero_chr36(GATE_SOURCE)

    def test_02_boundary_limits_t0_and_large_t_and_bool_guard(self) -> None:
        spec = (0.0, 0.5, 1.5, 3.0, 5.0)
        st0 = HeatKernelVendiAnalyzer.evaluate(spec, 0.0)
        self.assertAlmostEqual(st0.d1_shannon, 5.0, places=12)
        self.assertAlmostEqual(st0.d2_collision, 5.0, places=12)
        self.assertAlmostEqual(st0.d1_dt, 0.0, places=12)
        self.assertAlmostEqual(st0.d2_dt, 0.0, places=12)
        self.assertLess(st0.d1_d2t, 0.0)
        self.assertAlmostEqual(st0.d2_d2t, 2.0 * st0.d1_d2t, places=12)

        st_inf = HeatKernelVendiAnalyzer.evaluate(spec, 80.0)
        self.assertAlmostEqual(st_inf.d1_shannon, 1.0, places=9)
        self.assertAlmostEqual(st_inf.d2_collision, 1.0, places=9)

        spec_m2 = (0.0, 0.0, 1.2, 2.4, 4.8)
        st_m2 = HeatKernelVendiAnalyzer.evaluate(spec_m2, 80.0)
        self.assertAlmostEqual(st_m2.d1_shannon, 2.0, places=9)
        self.assertAlmostEqual(st_m2.d2_collision, 2.0, places=9)

        with self.assertRaises(ValueError):
            HeatKernelVendiAnalyzer.evaluate(spec, True)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            HeatKernelVendiAnalyzer.evaluate((0.0, False, 1.0), 0.5)  # type: ignore[arg-type]

    def test_03_exact_first_and_second_derivatives_vs_finite_difference(self) -> None:
        spec = (0.0, 0.35, 0.9, 1.75, 2.8, 4.2)
        eps1 = 1e-6
        eps2 = 1e-4
        for t in (0.08, 0.3, 0.9, 1.8, 3.5):
            mid = HeatKernelVendiAnalyzer.evaluate(spec, t)
            hi1 = HeatKernelVendiAnalyzer.evaluate(spec, t + eps1)
            lo1 = HeatKernelVendiAnalyzer.evaluate(spec, t - eps1)
            hi2 = HeatKernelVendiAnalyzer.evaluate(spec, t + eps2)
            lo2 = HeatKernelVendiAnalyzer.evaluate(spec, t - eps2)

            fd_d1_1 = (hi1.d1_shannon - lo1.d1_shannon) / (2.0 * eps1)
            fd_d1_2 = (hi2.d1_shannon - 2.0 * mid.d1_shannon + lo2.d1_shannon) / (eps2 * eps2)
            self.assertLess(abs(mid.d1_dt - fd_d1_1), 1e-8)
            self.assertLess(abs(mid.d1_d2t - fd_d1_2), 1e-6)
            self.assertLess(mid.d1_dt, 0.0)

            fd_d2_1 = (hi1.d2_collision - lo1.d2_collision) / (2.0 * eps1)
            fd_d2_2 = (hi2.d2_collision - 2.0 * mid.d2_collision + lo2.d2_collision) / (eps2 * eps2)
            self.assertLess(abs(mid.d2_dt - fd_d2_1), 1e-8)
            self.assertLess(abs(mid.d2_d2t - fd_d2_2), 1e-6)
            self.assertLess(mid.d2_dt, 0.0)

    def test_04_seed_k10_anchor_exact_reproduction(self) -> None:
        seed = (0.1, 0.4, 0.9, 1.6, 2.5, 3.6)
        s01 = HeatKernelVendiAnalyzer.evaluate(seed, 0.1)
        s20 = HeatKernelVendiAnalyzer.evaluate(seed, 2.0)
        self.assertAlmostEqual(s01.d1_shannon, 5.957416, places=6)
        self.assertAlmostEqual(s01.d2_collision, 5.917335, places=6)
        self.assertAlmostEqual(s20.d1_shannon, 2.890675, places=6)
        self.assertAlmostEqual(s20.d2_collision, 2.435683, places=6)

    def test_05_n8_and_n16_ensemble_peak_window_stationarity_and_concavity(self) -> None:
        cat = build_canonical_graph_laplacian_spectra_n8_and_n16()
        for fam_key in ("combinatorial_n8", "trace_normalized_n16"):
            for order in (1, 2):
                pk = HeatKernelVendiAnalyzer.find_ensemble_peak_window(cat[fam_key], order=order)
                self.assertGreater(pk["t_star"], 0.01)
                self.assertLess(pk["t_star"], 20.0)
                self.assertLess(abs(pk["first_deriv_at_t_star"]), 1e-8)
                self.assertLess(pk["second_deriv_at_t_star"], 0.0)
                self.assertLess(pk["fwhm_window_low"], pk["t_star"])
                self.assertGreater(pk["fwhm_window_high"], pk["t_star"])

        pk8 = HeatKernelVendiAnalyzer.find_ensemble_peak_window(cat["combinatorial_n8"], order=1)
        regs = pk8["regimes_at_t_star"]
        self.assertLess(regs["K_8_complete"]["d1_shannon"], regs["C_8_cycle"]["d1_shannon"])
        self.assertLess(regs["C_8_cycle"]["d1_shannon"], regs["P_8_path"]["d1_shannon"])

    def test_06_pairwise_peak_window_interior_optimality(self) -> None:
        cat = build_canonical_graph_laplacian_spectra_n8_and_n16()["trace_normalized_n16"]
        pw = HeatKernelVendiAnalyzer.find_pairwise_peak_window(
            cat["B_8_8_sybil_barbell"], cat["Q_4_hypercube"], order=1
        )
        self.assertGreater(pw["max_abs_gap"], 1.99)
        self.assertLess(abs(pw["gap_first_deriv_at_t_star"]), 1e-8)
        for probe_t in (0.02, 0.1, 10.0, 30.0):
            g_probe = abs(
                HeatKernelVendiAnalyzer.pairwise_gap_and_derivs(
                    cat["B_8_8_sybil_barbell"], cat["Q_4_hypercube"], probe_t, order=1
                )[0]
            )
            self.assertGreater(pw["max_abs_gap"], g_probe)

    def test_07_trt775e62b6_dualtier_ast_hash_invariance(self) -> None:
        rep = run_trt775e62b6_dualtier_ast_hash_benchmark()
        self.assertEqual(rep["raw_ast_unparse_recall"], 0.0)
        self.assertEqual(rep["canonical_alpha_defuse_recall"], 1.0)
        self.assertEqual(rep["distinct_operator_false_positives"], 0)

    def test_08_konu4_12op_vendi_and_sybil_discrimination(self) -> None:
        self.assertEqual(len(SHOWCASE_12_AST_OPERATORS), 12)
        rep = run_konu4_ast_showcase_and_stealth_sybil_heat_benchmark()
        self.assertGreaterEqual(rep["vendi_vs1_diverse_12op"], 3.0)
        self.assertGreaterEqual(rep["vendi_vs2_diverse_12op"], 3.0)
        self.assertGreater(rep["peak_vs_short_time_gain_ratio"], 2.5)
        self.assertEqual(rep["blg_bf595dac_veron_5025km_k3_usd"], "42.76 USD")

    def test_09_pure_ast_zero_dunder_5ring_gate(self) -> None:
        g = verify_pure_ast_and_zero_dunder_gate(pbt_trials=1000, seed=42)
        self.assertEqual(g["dunders_invoked"], 0)
        self.assertEqual(g["is_op_identity_guards"], 555)
        self.assertEqual(g["canonical_witness_34920_bps"], 34920)
        self.assertEqual(konu4_heat_vendi_peak_time_gate_bps(0, 1, 99, 99, 100), -26000)
        self.assertEqual(konu4_heat_vendi_peak_time_gate_bps(-1, 1, 99, 99, 100), -29000)

    def test_10_full_verification_and_sarif_export(self) -> None:
        full = run_full_is_amulayi_596c98_verification(pbt_trials=1000)
        self.assertEqual(full["live_gate_score_bps"], 34920)
        self.assertEqual(full["kural3_chr36_bytes"], 0)
        sarif = export_sarif_report(full)
        self.assertEqual(sarif["version"], "2.1.0")
        self.assertEqual(json.dumps(sarif).encode("utf-8").count(36), 0)


if __name__ == "__main__":
    unittest.main()
