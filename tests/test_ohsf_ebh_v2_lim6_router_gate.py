#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Unit and property tests for ProofGate /v2/audit/ohsf-ebh Lim6 + Weighted Rank e-BH Router."""
from __future__ import annotations

from fractions import Fraction
import json
import pathlib
import unittest

try:
    from proofgate import ohsf_ebh_v2_lim6_router_gate as mod
except ImportError:
    import ohsf_ebh_v2_lim6_router_gate as mod


class TestProofGateOhsfEbhV2Lim6Router(unittest.TestCase):
    def test_01_kural3_zero_chr36_across_sources(self) -> None:
        mod_bytes = pathlib.Path(mod.__file__).read_bytes()
        test_bytes = pathlib.Path(__file__).read_bytes()
        self.assertEqual(mod_bytes.count(36), 0)
        self.assertEqual(test_bytes.count(36), 0)

    def test_02_lim_theorem6_exact_polynomial_deflator_and_grid_optimality(self) -> None:
        cert = mod.solve_lim_theorem6_level_deflation(
            100_000, 100, Fraction(2), Fraction(1, 10)
        )
        self.assertTrue(cert["theorem6_valid_b_le_n"])
        self.assertFalse(cert["collapse_cone_triggered"])
        q_star = cert["q_deflated_fraction"]
        self.assertGreater(q_star, Fraction(697, 10000))
        self.assertLess(q_star, Fraction(698, 10000))
        self.assertTrue(cert["step_plus1_violates"])

        kappa = Fraction(2, 100_000)
        a0 = Fraction(13863, 2500) * Fraction(2 * 100, 100_000)
        a2 = (1 + kappa) * (1 + Fraction(13863, 15000) * Fraction(2 * 100, 100_000))
        a1_sq = (Fraction(403, 250) ** 2) * (1 + kappa) * Fraction(2 * 100, 100_000)
        q_naive = Fraction(74585, 1_000_000)
        rem_naive = Fraction(1, 10) - a0 - a2 * q_naive
        self.assertGreater(a1_sq * q_naive, rem_naive * rem_naive)

    def test_03_b_le_n_collapse_cone_reroutes_to_weighted_rank_ebh(self) -> None:
        cert330 = mod.solve_lim_theorem6_level_deflation(
            330, 40, Fraction(1), Fraction(1, 10)
        )
        self.assertTrue(cert330["phase_barrier_exceeded"])
        self.assertEqual(cert330["q_deflated"], "0")

        payload = {
            "calibration_scores": [f"{i}/330" for i in range(1, 331)],
            "test_scores": ["0", "1/10000", "2/10000", "3/10000", "4/10000"] + ["329/330"] * 35,
            "test_weights": ["1"] * 40,
            "alpha": "1/10",
        }
        res = mod.route_and_evaluate_ohsf_ebh(payload)
        self.assertEqual(
            res["selected_route"],
            "R2_B_LE_N_COLLAPSE_OR_HIER_FALLBACK_WEIGHTED_RANK_EBH",
        )
        self.assertEqual(res["selected_indices"], [0, 1, 2, 3, 4])

    def test_04_b_gt_n_lim_f2_exact_violation_and_r3_weighted_rank_ebh_control(self) -> None:
        f2 = mod.verify_lim_f2_and_b_gt_n_exact_counterexamples()
        self.assertEqual(f2["lim_f2_wbh_fdr"], "393728107849/492032000000")
        self.assertEqual(f2["lim_f2_wbh_excess"], "102507849/492032000000")
        self.assertTrue(f2["lim_f2_wbh_violates_q"])
        self.assertTrue(f2["lim_f2_weighted_rank_closed_ebh_controls_q"])

        bad_req = {
            "calibration_scores": ["0", "1", "2", "2", "2"],
            "calibration_weights": ["50", "3", "1", "1", "1"],
            "test_scores": ["0", "1"],
            "test_weights": ["50", "3"],
            "alpha": "4/5",
            "requested_method": "plain_wbh",
        }
        res_bad = mod.route_and_evaluate_ohsf_ebh(bad_req)
        self.assertEqual(res_bad["verdict"], "REJECT")
        self.assertIn("PG-OHSF-R01", [f["rule_id"] for f in res_bad["findings"]])

    def test_05_symmetric_rnht_discrete_ties_and_closed_ebh_power_gain(self) -> None:
        ev, meta = mod.symmetric_rnht_atom_coalesced_evalue(
            [Fraction(7)] * 9,
            [Fraction(1 + (i % 4)) for i in range(9)],
            Fraction(7),
            Fraction(5),
            cal_propensities=[Fraction(1, 5)] * 9,
            test_propensity=Fraction(1, 5),
            pi_floor=Fraction(1, 10),
            q_rank=Fraction(1, 10),
        )
        self.assertEqual(ev, Fraction(1, 1))
        self.assertEqual(meta["distinct_atoms"], 1)

        clamped = mod.weighted_rank_ebh_and_closed_ebh(
            [Fraction(1), Fraction(1, 1000), Fraction(1, 1000)],
            Fraction(1, 10),
            hypothesis_weights=[Fraction(1_000_000), Fraction(1), Fraction(1)],
        )
        self.assertTrue(clamped["weight_budget_clamped"])
        norm_sum = sum(Fraction(s) for s in clamped["normalized_weights"])
        self.assertEqual(norm_sum, Fraction(3, 1))

        cebh = mod.weighted_rank_ebh_and_closed_ebh(
            [Fraction(19), Fraction(9, 2), Fraction(9, 2), Fraction(9, 2)],
            Fraction(1, 5),
            enable_closed_ebh=True,
        )
        self.assertEqual(cebh["baseline_rejections"], [])
        self.assertEqual(cebh["closed_ebh_rejections"], [0, 1, 2, 3])

    def test_06_hierarchical_multigroup_and_causal_delayed_quarantine(self) -> None:
        payload = {
            "calibration_groups": {
                "1": [{"score": f"{i}/25", "weight": "1"} for i in range(1, 26)],
                "2": [{"score": f"{i}/25", "weight": "2"} for i in range(1, 26)],
                "3": [{"score": f"{i}/25", "weight": "1"} for i in range(1, 26)],
            },
            "delayed_feedback": [
                {"group_id": 1, "score": "9/10", "weight": "1", "is_null": True, "reveal_step": 3},
                {"group_id": 1, "score": "0", "weight": "50", "is_null": True, "reveal_step": 10},
            ],
            "current_step": 5,
            "candidates": [
                {"score": "0", "weight": "1", "group_id": 1, "rank_weight": "1"},
                {"score": "95/100", "weight": "1", "group_id": 2, "rank_weight": "1"},
            ],
            "alpha": "1/5",
            "q_between": "1/3",
        }
        res = mod.route_and_evaluate_ohsf_ebh(payload)
        self.assertEqual(res["verdict"], "ACCEPT")
        self.assertEqual(res["quarantine_telemetry"]["admitted_null_feedback"], 1)
        self.assertEqual(res["quarantine_telemetry"]["quarantined_future_feedback"], 1)
        self.assertEqual(res["quarantine_telemetry"]["temporal_leakage"], 0)
        self.assertIn(0, res["selected_indices"])

    def test_07_http_cloudrun_sarif_v210_and_security_guards(self) -> None:
        req = {
            "calibration_scores": ["1/10", "2/10", "3/10", "4/10", "5/10"],
            "test_scores": ["0", "9/10"],
            "test_weights": ["20", "1"],
            "alpha": "1/5",
        }
        body = json.dumps(req).encode("utf-8")
        st_j, _, out_j = mod.handle_ohsf_ebh_v2_http(
            "POST", "/v2/audit/ohsf-ebh", {"Content-Type": "application/json"}, body
        )
        self.assertEqual(st_j, 200)
        self.assertEqual(out_j.count(36), 0)
        parsed_j = json.loads(out_j.decode("utf-8"))
        self.assertEqual(parsed_j["selected_route"], "R3_B_GT_N_WEIGHTED_RANK_EBH")

        st_s, hdr_s, out_s = mod.handle_ohsf_ebh_v2_http(
            "POST", "/v2/audit/ohsf-ebh/sarif", {"Content-Type": "application/json"}, body
        )
        self.assertEqual(st_s, 200)
        self.assertIn("application/sarif+json", hdr_s["Content-Type"])
        sarif_doc = json.loads(out_s.decode("utf-8"))
        self.assertEqual(sarif_doc["version"], "2.1.0")
        self.assertEqual(sarif_doc["runs"][0]["columnKind"], "utf16CodeUnits")

        chr36_payload = b'{"alpha":"1/10","note":"cost ' + bytes([36]) + b'5"}'
        st_k3, _, _ = mod.handle_ohsf_ebh_v2_http(
            "POST", "/v2/audit/ohsf-ebh", {"Content-Type": "application/json"}, chr36_payload
        )
        self.assertEqual(st_k3, 422)

    def test_08_full_selftest_odessy_vendi_and_6ring_gate(self) -> None:
        rep = mod.run_full_ohsf_v24_self_test()
        self.assertEqual(rep["verdict"], "ACCEPT")
        self.assertGreaterEqual(rep["vendi_12op_portfolio"]["qvs_2"], 3.0)
        self.assertTrue(rep["vendi_12op_portfolio"]["all_loo_vas_2_positive"])
        self.assertEqual(rep["odessy_ast_cloner"]["mismatches"], 0)
        self.assertEqual(rep["pure_ast_6ring_gate"]["mixed_hessian"], 2)


if __name__ == "__main__":
    unittest.main()
