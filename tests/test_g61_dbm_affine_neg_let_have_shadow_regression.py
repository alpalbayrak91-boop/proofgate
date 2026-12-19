# SPDX-License-Identifier: MIT
"""Regression and before/after mutation tests for G6.1 DBM affine/negation
parsing and destructuring let/have binder shadowing:
  1) Exact Int DBM difference-form inequalities ('x - y <= -1', '-x <= -y - 1',
     'x + 1 + 1 <= y') previously returned None in _parse_linear_side and
     failed open as ACCEPT.
  2) Negated order/equality premises ('¬ (x ≤ y)', 'Not (x < y)', '¬ (x = y)')
     previously skipped DBM edge extraction and failed open as ACCEPT.
  3) Destructuring let ('let (n, _) := ...', 'let ⟨n, _⟩ := ...') and have
     bindings ('have n : Nat := 0', 'have (n, _) := ...') previously leaked
     outer variable guards into shadowed subexpressions.
  4) Soundness boundary: Nat truncated subtraction ('n - m >= 0'), unnamed
     'have : m <= n := h', and non-shadowing let/have binders remain ACCEPT
     with zero false positives.
"""

import unittest

from proofgate.g61_dbm_hardening import audit_g61_dbm_source


class TestG61DbmAffineNegLetHaveShadowRegression(unittest.TestCase):
    def _audit(self, src: str):
        res = audit_g61_dbm_source(src)
        codes = [
            v.get("code", v.get("rule", v.get("kind"))) if isinstance(v, dict) else str(v)
            for v in (res.get("violations") or [])
        ]
        return res.get("verdict"), codes

    def test_01_dbm_difference_unary_neg_and_chained_add_vacuity_rejected(self):
        bad_cases = [
            (
                "diff_form_int",
                "theorem t_d1 (x y : Int) (h1 : x - y <= -1) (h2 : y <= x) : x = y := by omega",
            ),
            (
                "diff_form_two_sided",
                "theorem t_d2 (x y : Int) (h1 : x - y <= -1) (h2 : y - x <= 0) : x = y := by omega",
            ),
            (
                "unary_neg_var_int",
                "theorem t_d3 (x y : Int) (h1 : -x <= -y - 1) (h2 : x <= y) : x = y := by omega",
            ),
            (
                "chained_add_const_int",
                "theorem t_d4 (x y : Int) (h1 : x + 1 + 1 <= y) (h2 : y <= x + 1) : x = y := by omega",
            ),
            (
                "chained_add_const_nat",
                "theorem t_d5 (n m : Nat) (h1 : n + 1 + 1 <= m) (h2 : m <= n + 1) : n = m := by omega",
            ),
        ]
        for name, src in bad_cases:
            with self.subTest(case=name):
                verdict, codes = self._audit(src)
                self.assertEqual(verdict, "REJECT", f"{name}: expected REJECT, got {verdict} ({codes})")
                self.assertIn("REJECT_G61_ExactIntFractionDBMVacuityGuardV2", codes)

    def test_02_dbm_negated_order_and_equality_premises_rejected(self):
        bad_cases = [
            (
                "neg_le_unicode",
                "theorem t_n1 (x y : Int) (h1 : ¬ (x ≤ y)) (h2 : x ≤ y) : x = y := by omega",
            ),
            (
                "neg_lt_ascii_not",
                "theorem t_n2 (x y : Int) (h1 : Not (x < y)) (h2 : x < y) : x = y := by omega",
            ),
            (
                "neg_eq_contradiction",
                "theorem t_n3 (x y : Int) (h1 : ¬ (x = y)) (h2 : x = y) : x + 1 = y := by omega",
            ),
            (
                "double_neg_vacuity",
                "theorem t_n4 (x y : Int) (h1 : ¬ ¬ (x < y)) (h2 : y <= x) : x = y := by omega",
            ),
        ]
        for name, src in bad_cases:
            with self.subTest(case=name):
                verdict, codes = self._audit(src)
                self.assertEqual(verdict, "REJECT", f"{name}: expected REJECT, got {verdict} ({codes})")
                self.assertIn("REJECT_G61_ExactIntFractionDBMVacuityGuardV2", codes)

    def test_03_destructuring_let_and_have_shadowing_rejected(self):
        bad_cases = [
            (
                "let_tuple_shadow_sub",
                "theorem t_s1 (n m : Nat) (h : m ≤ n) : let (n, _) := (0, 1); n - m = 0 := by rfl",
                "REJECT_G61_NatInfixSubGuardV2",
            ),
            (
                "let_angle_shadow_sub",
                "theorem t_s2 (n m : Nat) (h : m ≤ n) : let ⟨n, _⟩ := (⟨0, 1⟩ : Nat × Nat); n - m = 0 := by rfl",
                "REJECT_G61_NatInfixSubGuardV2",
            ),
            (
                "have_ident_shadow_sub",
                "theorem t_s3 (n m : Nat) (h : m ≤ n) : have n : Nat := 0; n - m = 0 := by rfl",
                "REJECT_G61_NatInfixSubGuardV2",
            ),
            (
                "have_tuple_shadow_div",
                "theorem t_s4 (n : Nat) (h : n ≠ 0) : have (n, _) := (0, 1); 1 / n = 0 := by rfl",
                "REJECT_G61_DivZeroJunkGuardV5",
            ),
        ]
        for name, src, expected_code in bad_cases:
            with self.subTest(case=name):
                verdict, codes = self._audit(src)
                self.assertEqual(verdict, "REJECT", f"{name}: expected REJECT, got {verdict} ({codes})")
                self.assertIn(expected_code, codes)

    def test_04_clean_satisfiable_and_non_shadowing_zero_fp(self):
        clean_cases = [
            (
                "clean_diff_sat",
                "theorem c_1 (x y : Int) (h1 : x - y <= 1) (h2 : y <= x) : x + y = y + x := by omega",
            ),
            (
                "clean_neg_le_sat",
                "theorem c_2 (x y : Int) (h1 : ¬ (x ≤ y)) (h2 : y ≤ x) : x + y = y + x := by omega",
            ),
            (
                "clean_unary_neg_sat",
                "theorem c_3 (x y : Int) (h1 : -x <= -y + 1) (h2 : x <= y) : x + y = y + x := by omega",
            ),
            (
                "clean_chained_add_sat",
                "theorem c_4 (x y : Int) (h1 : x + 1 + 1 <= y) (h2 : y <= x + 2) : x + y = y + x := by omega",
            ),
            (
                "clean_let_tuple_other_var",
                "theorem c_6 (n m : Nat) (h : m ≤ n) : let (k, _) := (0, 1); n - m + k = n - m := by omega",
            ),
            (
                "clean_let_angle_other_var",
                "theorem c_7 (n m : Nat) (h : m ≤ n) : let ⟨k, _⟩ := (⟨0, 1⟩ : Nat × Nat); n - m + k = n - m := by omega",
            ),
            (
                "clean_have_other_var",
                "theorem c_8 (n m : Nat) (h : m ≤ n) : have k : Nat := 0; n - m + k = n - m := by omega",
            ),
            (
                "clean_unnamed_have_preserves_guard",
                "theorem c_9 (n m : Nat) (h : m ≤ n) : have : m ≤ n := h; n - m = n - m := by rfl",
            ),
        ]
        for name, src in clean_cases:
            with self.subTest(case=name):
                verdict, codes = self._audit(src)
                self.assertEqual(verdict, "ACCEPT", f"{name}: unexpected REJECT ({codes})")



    def test_05_nat_truncated_sub_does_not_trigger_false_dbm_vacuity(self):
        verdict, codes = self._audit(
            "theorem c_nat_trunc (n m : Nat) (h1 : n < m) (h2 : n - m >= 0) : n + m = m + n := by omega"
        )
        self.assertNotIn("REJECT_G61_ExactIntFractionDBMVacuityGuardV2", codes)

if __name__ == "__main__":
    unittest.main()
