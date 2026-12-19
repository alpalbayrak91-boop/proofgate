# SPDX-License-Identifier: MIT
"""Mutation-boundary regression tests for G90 v2 COI-Reachability (Unicode, AST, huge int, list bounds)."""
from __future__ import annotations

import unittest

from vitrin.proofgate_g90_v2_hardened_veratn_refactor_coi_vendi_gate import (
    audit_coi_reachability_cleanup_v2,
)


class TestG90V2CoiMutationBoundaryHardening(unittest.TestCase):
    def test_m1_zwsp_bom_invisible_format_chars_rejected(self) -> None:
        res = audit_coi_reachability_cleanup_v2(
            "aes_key_valid",
            7,
            7,
            0,
            10,
            [("bin_1", True), ("bin_1\u200b", True), ("\ufeffbin_1", True)],
        )
        self.assertEqual(res.proved_unreachable, 1)
        self.assertTrue(any(v.startswith("invalid_bin_id_control_or_format:") for v in res.violations))
        self.assertLess(res.score, 60)

    def test_m2_nfkc_fullwidth_duplicate_bin_rejected(self) -> None:
        res = audit_coi_reachability_cleanup_v2(
            "aes_key_valid",
            7,
            7,
            0,
            10,
            [("bin_1", True), ("\uff42\uff49\uff4e_\uff11", True)],
        )
        self.assertEqual(res.proved_unreachable, 1)
        self.assertEqual(res.duplicate_bins_rejected, 1)
        self.assertIn("duplicate_unreachable_bin:bin_1", res.violations)
        self.assertLess(res.score, 60)

    def test_m3_m6_forbidden_ast_expr_nodes_and_dunder_rejected(self) -> None:
        cases = (
            ("__import__('os').system('id')", "coi_target_forbidden_ast_node:Call"),
            ("(lambda x: x)(aes_key_valid)", "coi_target_forbidden_ast_node:Lambda"),
            ("aes_key_valid.__class__.__mro__", "coi_target_dunder_escape:__class__"),
            ("(x := aes_key_valid)", "coi_target_forbidden_ast_node:NamedExpr"),
        )
        for expr, expected in cases:
            with self.subTest(expr=expr):
                res = audit_coi_reachability_cleanup_v2(expr, 8, 8, 0, 10, [])
                self.assertIn(expected, res.violations)
                self.assertLess(res.score, 60)

    def test_m7_constant_bool_shortcircuit_rejected(self) -> None:
        r_or = audit_coi_reachability_cleanup_v2("True or aes_key_valid", 8, 8, 0, 10, [])
        self.assertIn("coi_target_constant_shortcircuit:OrTrue", r_or.violations)
        self.assertLess(r_or.score, 60)

        r_and = audit_coi_reachability_cleanup_v2("False and aes_key_valid", 8, 8, 0, 10, [])
        self.assertIn("coi_target_constant_shortcircuit:AndFalse", r_and.violations)
        self.assertLess(r_and.score, 60)

    def test_m8_huge_int_no_overflow_error(self) -> None:
        res = audit_coi_reachability_cleanup_v2("aes_key_valid", 10**310, 10**310, 0, 10**311, [])
        self.assertEqual(res.violations, ())
        self.assertEqual(res.raw_coverage_pct, 10.0)
        self.assertEqual(res.effective_coverage_pct, 10.0)
        self.assertEqual(res.score, 10)

    def test_m11_nul_control_char_bin_id_rejected(self) -> None:
        res = audit_coi_reachability_cleanup_v2(
            "aes_key_valid", 7, 7, 0, 10, [("bin_1", True), ("bin_1\x00", True)]
        )
        self.assertEqual(res.proved_unreachable, 1)
        self.assertTrue(any(v.startswith("invalid_bin_id_control_or_format:") for v in res.violations))
        self.assertLess(res.score, 60)

    def test_m12_oversized_unreachable_proofs_list_rejected(self) -> None:
        oversized = [(f"bin_{i}", True) for i in range(15)]
        res = audit_coi_reachability_cleanup_v2("aes_key_valid", 5, 5, 0, 10, oversized)
        self.assertIn("unreachable_proofs_exceeds_raw_denom", res.violations)
        self.assertLess(res.score, 60)

    def test_nan_and_inf_counts_remain_rejected(self) -> None:
        for bad in (float("nan"), float("inf"), float("-inf")):
            with self.subTest(bad=bad):
                res = audit_coi_reachability_cleanup_v2("aes_key_valid", bad, bad, 0, 10, [])  # type: ignore[arg-type]
                self.assertIn("non_exact_int_coverage_counts", res.violations)
                self.assertEqual(res.score, 0)


if __name__ == "__main__":
    unittest.main()
