# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit tests for ProofGate Base-Aware Numeral, Paired-Condition Calibration & Resource-Fidelity Gate."""

from __future__ import annotations

import ast
import importlib.util
import inspect
import pathlib
import sys
import unittest

_GATE_PATH = pathlib.Path(__file__).resolve().parents[1] / "proofgate" / "base_paired_audit_gate.py"
_SPEC = importlib.util.spec_from_file_location("base_paired_audit_gate", _GATE_PATH)
assert _SPEC is not None and _SPEC.loader is not None
_MOD = importlib.util.module_from_spec(_SPEC)
_SPEC.loader.exec_module(_MOD)


def _load_optional_radar_module():
    """Load workspace tools/radar_20261205_bilimsel_veri_audit.py when present (portable in CI)."""
    here = pathlib.Path(__file__).resolve()
    for parent in here.parents:
        candidate = parent / "tools" / "radar_20261205_bilimsel_veri_audit.py"
        if candidate.is_file():
            spec = importlib.util.spec_from_file_location("radar_20261205_bilimsel_veri_audit", candidate)
            if spec is not None and spec.loader is not None:
                mod = importlib.util.module_from_spec(spec)
                sys.modules["radar_20261205_bilimsel_veri_audit"] = mod
                spec.loader.exec_module(mod)
                return mod
    return None


_RADAR = _load_optional_radar_module()


class TestProofGateBasePairedAuditGate(unittest.TestCase):
    def test_01_radix_parsing_and_hex_decimal_conflation_guard(self) -> None:
        self.assertEqual(_MOD.parse_numeral_in_base_strict("0x30", 16), 48)
        self.assertEqual(_MOD.parse_numeral_in_base_strict("-0x10", 16), -16)
        self.assertEqual(_MOD.parse_numeral_in_base_strict("0b1010", 2), 10)
        self.assertEqual(_MOD.parse_numeral_in_base_strict("0o77", 8), 63)
        self.assertIsNone(_MOD.parse_numeral_in_base_strict("0x30", 10))
        self.assertIsNone(_MOD.parse_numeral_in_base_strict("1_000", 10))
        self.assertIsNone(_MOD.parse_numeral_in_base_strict(123, 10))
        with self.assertRaises(ValueError):
            _MOD.parse_numeral_in_base_strict("10", True)
        with self.assertRaises(ValueError):
            _MOD.parse_numeral_in_base_strict("10", 10.0)
        eq_hex, diff_hex = _MOD.compare_math_answers_base_aware_strict("0x30", "30", 16)
        self.assertTrue(eq_hex)
        self.assertEqual(diff_hex, 0)
        eq_dec, diff_dec = _MOD.compare_math_answers_base_aware_strict("48", "30", 10)
        self.assertFalse(eq_dec)
        self.assertEqual(diff_dec, 18)

    def test_02_parity_with_radar_audit_and_calibration_gap(self) -> None:
        pairs = [(0.9, 0.2), (0.8, 0.75), (0.6, 0.55), (0.4, 0.8)]
        p_res = _MOD.paired_condition_calibration_strict(pairs, threshold=0.7)
        if _RADAR is not None:
            r_res = _RADAR.paired_condition_calibration(pairs, threshold=0.7)
            self.assertEqual(p_res["ranking_acc"], r_res["ranking_acc"])
            self.assertEqual(p_res["both_correct_acc"], r_res["both_correct_acc"])
        self.assertEqual(p_res["ranking_acc"], 0.75)
        self.assertEqual(p_res["both_correct_acc"], 0.25)
        self.assertEqual(p_res["calibration_gap"], 0.5)
        with self.assertRaises(ValueError):
            _MOD.paired_condition_calibration_strict([(float("nan"), 0.1)], 0.5)
        with self.assertRaises(ValueError):
            _MOD.paired_condition_calibration_strict([(0.9, 0.1)], float("inf"))

    def test_03_deduplicated_recall_any_vs_unbiased_mean(self) -> None:
        samples = [
            ("c1", True, True),
            ("c1", True, True),
            ("c1", True, True),
            ("c2", True, False),
            ("c3", True, False),
        ]
        p_res = _MOD.deduplicated_recall_audit_strict(samples)
        if _RADAR is not None:
            r_res = _RADAR.deduplicated_recall_audit(samples)
            self.assertEqual(p_res["raw_recall"], r_res["raw_recall"])
            self.assertEqual(p_res["dedup_any_recall"], r_res["dedup_recall"])
        self.assertAlmostEqual(p_res["raw_recall"], 0.6, places=6)
        self.assertAlmostEqual(p_res["dedup_mean_recall"], 1.0 / 3.0, places=5)
        self.assertLessEqual(p_res["dedup_mean_recall"], p_res["dedup_any_recall"])
        self.assertGreater(p_res["recall_inflation_drop_mean"], 0.26)
        with self.assertRaises(ValueError):
            _MOD.deduplicated_recall_audit_strict([("", True, True)])

    def test_04_pure_ast_gate_and_sarif_v210_emission(self) -> None:
        fn = _MOD.proofgate_base_paired_audit_gate_bps
        self.assertEqual(fn.__code__.co_names, ())
        tree = ast.parse(inspect.getsource(fn))
        self.assertEqual(len([n for n in ast.walk(tree) if isinstance(n, ast.Call)]), 0)
        self.assertEqual(len([n for n in ast.walk(tree) if isinstance(n, ast.Attribute)]), 0)
        self.assertEqual(fn(10000, 10000, 10000, 10000), 44000)
        self.assertEqual(fn(6000, 6000, 6000, 6000), 25440)
        self.assertEqual(fn(5999, 10000, 10000, 10000), -26800)
        self.assertEqual(fn(10001, 10000, 10000, 10000), -29800)

        sarif = _MOD.build_base_paired_sarif_v210(
            artifact_uri="audit/sample.json",
            findings=[
                {"rule_id": "PG-BASE-001", "message": "0x30 vs 30 conflation", "line": 12},
                {"rule_id": "PG-CAL-002", "message": "calibration_gap=0.5", "line": 15},
                {"rule_id": "PG-RES-004", "message": "fidelity_gain below target", "line": 20},
            ],
        )
        self.assertEqual(sarif["version"], "2.1.0")
        self.assertEqual(len(sarif["runs"][0]["results"]), 3)
        self.assertEqual(
            {r["ruleId"] for r in sarif["runs"][0]["results"]},
            {"PG-BASE-001", "PG-CAL-002", "PG-RES-004"},
        )

    def test_05_zero_chr36_in_gate_and_tests(self) -> None:
        for p in (_GATE_PATH, pathlib.Path(__file__).resolve()):
            self.assertEqual(p.read_bytes().count(36), 0, f"chr(36) in {p}")

    def test_06_optimal_threshold_separates_miscalibration_from_overlap(self) -> None:
        # Separable but miscalibrated at threshold=0.95
        sep_pairs = [(0.8, 0.3), (0.7, 0.2), (0.9, 0.4)]
        fixed = _MOD.paired_condition_calibration_strict(sep_pairs, threshold=0.95)
        self.assertEqual(fixed["ranking_acc"], 1.0)
        self.assertEqual(fixed["both_correct_acc"], 0.0)
        sweep = _MOD.find_optimal_paired_threshold_strict(sep_pairs)
        self.assertEqual(sweep["max_both_correct_acc"], 1.0)
        self.assertEqual(sweep["irreducible_overlap_gap"], 0.0)
        self.assertGreater(sweep["optimal_threshold"], 0.4)
        self.assertLessEqual(sweep["optimal_threshold"], 0.7)

        # Irreducible cross-pair score overlap: both pairs rank right, no single threshold fits both
        overlap_pairs = [(0.9, 0.7), (0.5, 0.2)]
        ov = _MOD.find_optimal_paired_threshold_strict(overlap_pairs)
        self.assertEqual(ov["ranking_acc"], 1.0)
        self.assertEqual(ov["max_both_correct_acc"], 0.5)
        self.assertEqual(ov["irreducible_overlap_gap"], 0.5)

    def test_07_resource_fidelity_tradeoff_audit_arxiv_2612_04801(self) -> None:
        # arXiv:2612.04801 benchmark: 76.2% vs 56.4% ReAct baseline at 0.00 USD
        ok_res = _MOD.resource_fidelity_tradeoff_audit_strict(
            [{"run_id": "r1", "fidelity": 0.762, "cost_usd": 0.0, "tokens": 12000}],
            baseline_fidelity=0.564,
            min_fidelity_gain=0.05,
            max_cost_per_fidelity_usd=1.0,
        )
        self.assertTrue(ok_res["passed"])
        self.assertAlmostEqual(ok_res["fidelity_gain_vs_baseline"], 0.198, places=6)
        self.assertEqual(ok_res["total_cost_usd"], 0.0)

        fail_res = _MOD.resource_fidelity_tradeoff_audit_strict(
            [{"run_id": "r2", "fidelity": 0.58, "cost_usd": 2.5, "tokens": 8000}],
            baseline_fidelity=0.564,
            min_fidelity_gain=0.05,
            max_cost_per_fidelity_usd=1.0,
        )
        self.assertFalse(fail_res["passed"])
        self.assertIn("FIDELITY_GAIN_BELOW_TARGET", fail_res["violations"])
        self.assertIn("COST_PER_FIDELITY_EXCEEDED", fail_res["violations"])

        with self.assertRaises(ValueError):
            _MOD.resource_fidelity_tradeoff_audit_strict(
                [{"run_id": "r3", "fidelity": 0.8, "cost_usd": -0.01}]
            )
        with self.assertRaises(ValueError):
            _MOD.resource_fidelity_tradeoff_audit_strict(
                [{"run_id": "r4", "fidelity": float("nan"), "cost_usd": 0.0}]
            )

    def test_08_composite_bundle_accept_and_deterministic_receipt(self) -> None:
        b1 = _MOD.audit_base_paired_scientific_bundle(
            artifact_uri="audit/clean.json",
            numeral_checks=[("0x30", "30", 16), ("0b1010", "1010", 2)],
            paired_scores=[(0.9, 0.2), (0.85, 0.3)],
            threshold=0.5,
            recall_samples=[("c1", True, True), ("c2", True, True)],
            resource_runs=[{"run_id": "exp-1", "fidelity": 0.762, "cost_usd": 0.0, "tokens": 5000}],
        )
        b2 = _MOD.audit_base_paired_scientific_bundle(
            artifact_uri="audit/clean.json",
            numeral_checks=[("0x30", "30", 16), ("0b1010", "1010", 2)],
            paired_scores=[(0.9, 0.2), (0.85, 0.3)],
            threshold=0.5,
            recall_samples=[("c1", True, True), ("c2", True, True)],
            resource_runs=[{"run_id": "exp-1", "fidelity": 0.762, "cost_usd": 0.0, "tokens": 5000}],
        )
        self.assertEqual(b1["verdict"], "ACCEPT")
        self.assertEqual(b1["gate_bps"], 44000)
        self.assertEqual(b1["finding_count"], 0)
        self.assertEqual(b1["jcs_sha256"], b2["jcs_sha256"])
        self.assertEqual(len(b1["jcs_sha256"]), 64)

    def test_09_composite_bundle_reject_emits_all_four_sarif_rules(self) -> None:
        bad = _MOD.audit_base_paired_scientific_bundle(
            artifact_uri="audit/hostile.json",
            numeral_checks=[("48", "30", 10)],
            paired_scores=[(0.9, 0.2), (0.8, 0.75), (0.6, 0.55), (0.4, 0.8)],
            threshold=0.7,
            recall_samples=[
                ("c1", True, True),
                ("c1", True, True),
                ("c1", True, True),
                ("c2", True, False),
                ("c3", True, False),
            ],
            resource_runs=[{"run_id": "bad-1", "fidelity": 0.50, "cost_usd": 5.0}],
            max_cost_per_fidelity_usd=1.0,
        )
        self.assertEqual(bad["verdict"], "REJECT")
        self.assertEqual(bad["gate_bps"], -26800)
        emitted = {r["ruleId"] for r in bad["sarif"]["runs"][0]["results"]}
        self.assertEqual(emitted, {"PG-BASE-001", "PG-CAL-002", "PG-DEDUP-003", "PG-RES-004"})

    def test_10_empty_inputs_fail_closed_cleanly(self) -> None:
        self.assertEqual(_MOD.find_optimal_paired_threshold_strict([])["n"], 0.0)
        self.assertFalse(_MOD.resource_fidelity_tradeoff_audit_strict([])["passed"])
        empty_bundle = _MOD.audit_base_paired_scientific_bundle(
            artifact_uri="audit/empty.json",
            numeral_checks=[],
            paired_scores=[],
            threshold=0.5,
            recall_samples=[],
        )
        self.assertEqual(empty_bundle["verdict"], "REJECT")
        self.assertEqual(empty_bundle["gate_bps"], -26800)


if __name__ == "__main__":
    unittest.main()
