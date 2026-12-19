# SPDX-License-Identifier: MIT
"""Regression tests for G90 v2 COI-Reachability B1-B5 bypass hardening."""
from __future__ import annotations

import unittest

from vitrin.proofgate_g90_v2_hardened_veratn_refactor_coi_vendi_gate import (
    audit_coi_reachability_cleanup_v2,
    g90_v2_pure_ast_gate,
    SENTINEL_FLOOR,
)


class TestG90V2CoiReachabilityB1B5Hardening(unittest.TestCase):
    def test_b1_whitespace_padded_duplicate_bin_ids_rejected(self) -> None:
        res = audit_coi_reachability_cleanup_v2(
            "aes_key_valid and knob_mode == 3",
            hits_before=7,
            hits_after_cleanup=7,
            simulator_confirmed_added_hits=0,
            raw_denom=10,
            unreachable_proofs=[("bin_1", True), (" bin_1 ", True), ("bin_1\t", True)],
        )
        self.assertEqual(res.proved_unreachable, 1)
        self.assertEqual(res.duplicate_bins_rejected, 2)
        self.assertIn("duplicate_unreachable_bin:bin_1", res.violations)
        self.assertLess(res.score, 60)

    def test_b2_constant_zero_knob_target_expr_rejected(self) -> None:
        for expr in ("True", "1 == 1", "42"):
            with self.subTest(expr=expr):
                res = audit_coi_reachability_cleanup_v2(expr, 8, 8, 0, 10, [])
                self.assertEqual(res.mapped_knobs, ())
                self.assertIn("coi_target_no_knobs", res.violations)
                self.assertLess(res.score, 60)

    def test_b3_statement_injection_in_target_expr_rejected(self) -> None:
        for expr in ("import os\nx = os.name", "a = 1", "def f(): pass"):
            with self.subTest(expr=expr):
                res = audit_coi_reachability_cleanup_v2(expr, 8, 8, 0, 10, [])
                self.assertIn("coi_target_syntax_error", res.violations)
                self.assertLess(res.score, 60)

    def test_b4_zero_coverage_not_inflated_to_floor60(self) -> None:
        res = audit_coi_reachability_cleanup_v2("aes_key_valid", 0, 0, 0, 100, [])
        self.assertEqual(res.effective_coverage_pct, 0.0)
        self.assertEqual(res.score, 0)
        self.assertEqual(g90_v2_pure_ast_gate(90, 90, res.score, 96, 90, 90), SENTINEL_FLOOR)

    def test_b5_non_sequence_unreachable_proofs_fail_closed(self) -> None:
        for bad in (None, "bin_1", 123, {"bin_1": True}):
            with self.subTest(bad=type(bad).__name__):
                res = audit_coi_reachability_cleanup_v2("aes_key_valid", 8, 8, 0, 10, bad)  # type: ignore[arg-type]
                self.assertIn("invalid_unreachable_proofs_container", res.violations)
                self.assertLess(res.score, 60)

    def test_valid_coi_cleanup_preserved(self) -> None:
        res = audit_coi_reachability_cleanup_v2(
            "aes_key_valid and not round_stall and knob_mode == 3",
            hits_before=8,
            hits_after_cleanup=8,
            simulator_confirmed_added_hits=1,
            raw_denom=12,
            unreachable_proofs=[("bin_dead_1", True), ("bin_dead_2", True)],
        )
        self.assertEqual(res.violations, ())
        self.assertEqual(res.proved_unreachable, 2)
        self.assertEqual(res.effective_coverage_pct, 90.0)
        self.assertEqual(res.score, 90)


if __name__ == "__main__":
    unittest.main()
