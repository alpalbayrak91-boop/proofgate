# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Unit tests for proofgate.bragg_cavity_gate (D1-D6 hardening, v1+v2 TMM physics, SARIF, KURAL-3)."""
from __future__ import annotations

import json
import math
import pathlib
import unittest

import proofgate
from proofgate.bragg_cavity_gate import (
    BRAGG_RULE_CATALOG,
    MAX_BILAYERS_HARD_CAP,
    MODULE_VERSION_BRAGG_CAVITY,
    asymmetric_center_transmission_analytic,
    asymmetric_optimal_substrate_impedance,
    bloch_half_trace,
    bloch_stopband,
    export_bragg_cavity_sarif_v210,
    is_strictly_in_fundamental_bloch_stopband,
    max_safe_bilayers_for_loss,
    proofgate_bragg_cavity_gate,
    proofgate_dual_cavity_gate,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


class TestBraggCavityGate(unittest.TestCase):
    def test_01_package_exports_and_version(self) -> None:
        self.assertEqual(MODULE_VERSION_BRAGG_CAVITY, "1.0.0")
        for sym in (
            "BRAGG_RULE_CATALOG",
            "BraggCavityGateResult",
            "MODULE_VERSION_BRAGG_CAVITY",
            "bloch_stopband",
            "bloch_half_trace",
            "export_bragg_cavity_sarif_v210",
            "max_safe_bilayers_for_loss",
            "proofgate_bragg_cavity_gate",
            "proofgate_dual_cavity_gate",
        ):
            self.assertTrue(hasattr(proofgate, sym), f"Missing top-level export: {sym}")
            self.assertIn(sym, proofgate.__all__)

    def test_02_d1_fail_closed_invalid_inputs(self) -> None:
        bad_calls = [
            {"phase_delta": True},
            {"phase_delta": False},
            {"phase_delta": float("nan")},
            {"phase_delta": float("inf")},
            {"phase_delta": float("-inf")},
            {"phase_delta": 0.5 * math.pi, "m_bilayers": True},
            {"phase_delta": 0.5 * math.pi, "m_bilayers": 0},
            {"phase_delta": 0.5 * math.pi, "m_bilayers": MAX_BILAYERS_HARD_CAP + 1},
            {"phase_delta": 0.5 * math.pi, "z1": 0.0},
            {"phase_delta": 0.5 * math.pi, "z2": -2.0},
            {"phase_delta": 0.5 * math.pi, "z1": 2.5, "z2": 2.5},
            {"phase_delta": 0.5 * math.pi, "gamma_noise": -1e-4},
            {"phase_delta": 0.5 * math.pi, "pass_threshold": 0.0},
            {"phase_delta": 0.5 * math.pi, "pass_threshold": 1.5},
        ]
        for kw in bad_calls:
            with self.subTest(kwargs=kw):
                res = proofgate_bragg_cavity_gate(**kw)
                self.assertFalse(res["passed"])
                self.assertEqual(res["rule_id"], "PG-BRAGG-INVALID-INPUT")
                self.assertEqual(res["score_bps"], 0)

    def test_03_d1_dual_cavity_fail_closed_invalid_inputs(self) -> None:
        for kw in (
            {"phase_delta": float("nan")},
            {"phase_delta": 0.5 * math.pi, "m_outer": True},
            {"phase_delta": 0.5 * math.pi, "m_center": 0},
            {"phase_delta": 0.5 * math.pi, "z1": 1.5, "z2": 1.5},
        ):
            with self.subTest(kwargs=kw):
                res = proofgate_dual_cavity_gate(**kw)
                self.assertFalse(res["passed"])
                self.assertEqual(res["rule_id"], "PG-BRAGG-INVALID-INPUT")
                self.assertEqual(res["score_bps"], 0)

    def test_04_d2_bloch_band_edge_and_periodic_aliasing_rejected(self) -> None:
        d_minus, d_plus, width = bloch_stopband(1.5, 4.2)
        self.assertGreater(width, 0.3 * math.pi)
        # Band edges have |Tr(B)/2| == 1 (not strictly evanescent)
        self.assertAlmostEqual(abs(bloch_half_trace(d_minus, 1.5, 4.2)), 1.0, places=12)
        self.assertAlmostEqual(abs(bloch_half_trace(d_plus, 1.5, 4.2)), 1.0, places=12)
        for edge_or_alias in (
            d_minus,
            d_plus,
            0.5 * math.pi + math.pi,
            0.5 * math.pi - math.pi,
            0.5 * math.pi + 2.0 * math.pi,
            -0.5 * math.pi,
        ):
            with self.subTest(phase=edge_or_alias):
                in_sb, _ = is_strictly_in_fundamental_bloch_stopband(edge_or_alias, 1.5, 4.2)
                self.assertFalse(in_sb)
                res = proofgate_bragg_cavity_gate(edge_or_alias, m_bilayers=4)
                self.assertFalse(res["passed"])
                self.assertEqual(res["rule_id"], "PG-BRAGG-OUTSIDE-STOPBAND")
                self.assertEqual(res["score_bps"], 1)

    def test_05_d3_sidelobe_blocked_and_unsafe_bypass_audited(self) -> None:
        # Default prefilter blocks 0.20*pi sidelobe
        guarded = proofgate_bragg_cavity_gate(0.20 * math.pi, m_bilayers=4)
        self.assertFalse(guarded["passed"])
        self.assertEqual(guarded["rule_id"], "PG-BRAGG-OUTSIDE-STOPBAND")
        self.assertGreater(guarded["T"], 0.5)

        # Silent bypass without explicit allow_unsafe_prefilter_bypass=True is denied
        denied = proofgate_bragg_cavity_gate(
            0.20 * math.pi, m_bilayers=4, enforce_stopband_prefilter=False
        )
        self.assertFalse(denied["passed"])
        self.assertEqual(denied["rule_id"], "PG-BRAGG-UNSAFE-PREFILTER-BYPASS")
        self.assertEqual(denied["score_bps"], 2)

        # Explicit diagnostic bypass exposes sidelobe leakage with warning finding and score_bps=2
        diag = proofgate_bragg_cavity_gate(
            0.20 * math.pi,
            m_bilayers=4,
            enforce_stopband_prefilter=False,
            allow_unsafe_prefilter_bypass=True,
        )
        self.assertTrue(diag["passed"])
        self.assertEqual(diag["decision"], "DIAGNOSTIC_PASS_UNGUARDED")
        self.assertEqual(diag["rule_id"], "PG-BRAGG-UNSAFE-PREFILTER-BYPASS")
        self.assertEqual(diag["score_bps"], 2)

    def test_06_d4_float64_overflow_guard(self) -> None:
        # High contrast eta=1000, m=30 -> eta^(60) = 1e180 > 1e140
        res = proofgate_bragg_cavity_gate(0.5 * math.pi, m_bilayers=30, z1=1.0, z2=1000.0, z_defect=1.0, z0=1.0)
        self.assertFalse(res["passed"])
        self.assertEqual(res["rule_id"], "PG-BRAGG-NUMERIC-OVERFLOW")
        self.assertEqual(res["score_bps"], 0)

    def test_07_single_cavity_resonance_and_stopband_rejection(self) -> None:
        res_pass = proofgate_bragg_cavity_gate(0.5 * math.pi, m_bilayers=4)
        self.assertTrue(res_pass["passed"])
        self.assertEqual(res_pass["decision"], "PASS_RESONANT_CAVITY")
        self.assertAlmostEqual(res_pass["T"], 1.0, places=12)
        self.assertLess(res_pass["R"], 1e-14)
        self.assertLess(res_pass["det_err"], 1e-12)
        self.assertEqual(res_pass["score_bps"], 20000)

        res_adv = proofgate_bragg_cavity_gate(0.45 * math.pi, m_bilayers=4)
        self.assertFalse(res_adv["passed"])
        self.assertEqual(res_adv["rule_id"], "PG-BRAGG-STOPBAND-ATTENUATED")
        self.assertGreater(res_adv["attenuation_dB"], 50.0)
        self.assertEqual(res_adv["score_bps"], 3)

    def test_08_d5_asymmetric_collapse_and_impedance_recovery(self) -> None:
        # m_left=4, m_right=3 -> T = sech^2(ln(1.5/4.2)) ~ 0.4013021846 < 0.5
        res_asym = proofgate_bragg_cavity_gate(0.5 * math.pi, m_bilayers=4, m_right=3)
        t_expected = asymmetric_center_transmission_analytic(4, 3, 1.5, 4.2)
        self.assertAlmostEqual(res_asym["T"], t_expected, places=12)
        self.assertLess(res_asym["T"], 0.41)
        self.assertFalse(res_asym["passed"])
        self.assertEqual(res_asym["rule_id"], "PG-BRAGG-STOPBAND-ATTENUATED")

        # Optimal substrate impedance Z_s_opt restores exact T = 1.0
        zs_opt = asymmetric_optimal_substrate_impedance(4, 3, 1.5, 4.2, 1.5)
        self.assertAlmostEqual(zs_opt, 11.76, places=10)
        res_rec = proofgate_bragg_cavity_gate(0.5 * math.pi, m_bilayers=4, m_right=3, zs=zs_opt)
        self.assertTrue(res_rec["passed"])
        self.assertAlmostEqual(res_rec["T"], 1.0, places=12)
        self.assertEqual(res_rec["score_bps"], 20000)

    def test_09_d5_lossy_q_ceiling_and_max_safe_bilayers(self) -> None:
        m_star = max_safe_bilayers_for_loss(gamma_noise=1e-3, m_cap=8)
        self.assertGreaterEqual(m_star, 1)
        self.assertLess(m_star, 6)
        res_ok = proofgate_bragg_cavity_gate(0.5 * math.pi, m_bilayers=m_star, gamma_noise=1e-3)
        self.assertTrue(res_ok["passed"])
        self.assertGreater(res_ok["A"], 0.0)
        res_drop = proofgate_bragg_cavity_gate(0.5 * math.pi, m_bilayers=m_star + 1, gamma_noise=1e-3)
        self.assertFalse(res_drop["passed"])

    def test_10_d5_coupled_dual_cavity_flat_top_and_rejection(self) -> None:
        res_center = proofgate_dual_cavity_gate(0.5 * math.pi, m_outer=2)
        self.assertTrue(res_center["passed"])
        self.assertEqual(res_center["decision"], "PASS_FLAT_TOP_DUAL_CAVITY")
        self.assertAlmostEqual(res_center["T"], 1.0, places=12)

        # Benign jitter 0.5005*pi passes dual cavity flat-top, whereas single m=4 rejects
        dual_jitter = proofgate_dual_cavity_gate(0.5005 * math.pi, m_outer=2)
        self.assertTrue(dual_jitter["passed"])
        self.assertGreater(dual_jitter["score_bps"], 15000)

        # Adversarial 0.45*pi is strongly rejected (> 50 dB)
        dual_adv = proofgate_dual_cavity_gate(0.45 * math.pi, m_outer=2)
        self.assertFalse(dual_adv["passed"])
        self.assertGreater(dual_adv["attenuation_dB"], 50.0)

        # Over-coupled (m_center=3 != 2*2) drops below 0.5 at exact center
        dual_over = proofgate_dual_cavity_gate(0.5 * math.pi, m_outer=2, m_center=3)
        self.assertFalse(dual_over["passed"])
        self.assertAlmostEqual(
            dual_over["T"], asymmetric_center_transmission_analytic(4, 3, 1.5, 4.2), places=12
        )

    def test_11_d6_non_compensatory_score_gap_and_sarif_v210_hygiene(self) -> None:
        sample_results = [
            proofgate_bragg_cavity_gate(float("nan")),
            proofgate_bragg_cavity_gate(0.20 * math.pi, m_bilayers=4),
            proofgate_bragg_cavity_gate(0.20 * math.pi, m_bilayers=4, enforce_stopband_prefilter=False),
            proofgate_bragg_cavity_gate(0.45 * math.pi, m_bilayers=4),
            proofgate_bragg_cavity_gate(0.50 * math.pi, m_bilayers=4),
        ]
        reject_max = max(r["score_bps"] for r in sample_results if not r["passed"])
        accept_min = min(r["score_bps"] for r in sample_results if r["passed"])
        self.assertLessEqual(reject_max, 3)
        self.assertGreaterEqual(accept_min - reject_max, 14997)

        sarif = export_bragg_cavity_sarif_v210(sample_results)
        self.assertEqual(sarif["version"], "2.1.0")
        self.assertEqual(len(sarif["runs"][0]["tool"]["driver"]["rules"]), len(BRAGG_RULE_CATALOG))
        self.assertEqual(len(sarif["runs"][0]["results"]), 4)
        raw = json.dumps(sarif, sort_keys=True)
        self.assertNotIn(chr(36), raw)

    def test_12_kural3_zero_chr36_and_zero_host_path_in_new_files(self) -> None:
        forbidden_prefix = "/" + "home" + "/" + "alp"
        for rel in ("proofgate/bragg_cavity_gate.py", "tests/test_bragg_cavity_gate.py"):
            data = (REPO_ROOT / rel).read_bytes()
            self.assertEqual(data.count(36), 0, f"Found chr(36) in {rel}")
            self.assertNotIn(forbidden_prefix, data.decode("utf-8"), f"Host path leak in {rel}")


if __name__ == "__main__":
    unittest.main()
