# SPDX-License-Identifier: MIT
"""Regression and mutation-boundary tests for G6.1 Lean 4 binder-shadowing
and DBM Nat-vacuity hardening:
  1) Default-value binders '(n : Nat := 0)', '(x : Int := 0)', '(n := 0)'
     previously triggered is_prop_hyp via '=' inside ':=' and failed to
     evict outer guards or register Nat/Int types.
  2) Mixed grouped + bare forall binders ('∀ (n : Nat) (h : n ≠ 0) n, ...'
     and '∀ n (m : Nat), ...') dropped bare identifiers outside brackets.
  3) Unicode strict-implicit binders '⦃n : Nat⦄' were ignored by delimiter
     scanners, causing both guard-shadow bypasses, missed DBM Nat vacuity,
     and false-positive return-colon splits on guarded '⦃n : Nat⦄ (h : n ≠ 0)'.
  4) Existential binders ('∃ n : Nat, ...' / 'exists (n : Nat), ...') leaked
     outer variable guards into the existential body.
"""

import unittest

from proofgate.g61_dbm_hardening import audit_g61_dbm_source


class TestG61DefaultMixedBinderAndDBMHardening(unittest.TestCase):
    def _codes(self, src: str):
        res = audit_g61_dbm_source(src)
        codes = [
            v.get("code", v.get("rule", v.get("kind"))) if isinstance(v, dict) else str(v)
            for v in (res.get("violations") or [])
        ]
        return res.get("verdict"), codes

    def test_default_value_binder_shadows_outer_div_and_sub_guards(self):
        cases = [
            (
                "nat_div_default",
                "theorem t_m1 (n : Nat) (h : n ≠ 0) (n : Nat := 0) : 1 / n = 1 / n := rfl",
                "REJECT_G61_DivZeroJunkGuardV5",
            ),
            (
                "int_div_default",
                "theorem t_m2 (x : Int) (h : x ≠ 0) (x : Int := 0) : (1 : Int) / x = 1 / x := rfl",
                "REJECT_G61_DivZeroJunkGuardV5",
            ),
            (
                "nat_sub_default",
                "theorem t_m3 (a b : Nat) (h : b ≤ a) (b : Nat := 10) : a - b = a - b := rfl",
                "REJECT_G61_NatInfixSubGuardV2",
            ),
            (
                "untyped_default",
                "theorem t_m24 (n : Nat) (h : n ≠ 0) (n := 0) : 1 / n = 1 / n := rfl",
                "REJECT_G61_DivZeroJunkGuardV5",
            ),
            (
                "expr_default",
                "theorem t_m25 (n : Nat) (h : n ≠ 0) (n : Nat := 1 + 1) : 1 / n = 1 / n := rfl",
                "REJECT_G61_DivZeroJunkGuardV5",
            ),
            (
                "forall_default",
                "theorem t_m9 (n : Nat) (h : n ≠ 0) : ∀ (n : Nat := 0), 1 / n = 1 / n := by intro _; rfl",
                "REJECT_G61_DivZeroJunkGuardV5",
            ),
            (
                "multiline_attr_default",
                "@[simp,\n  norm_cast]\ntheorem t_m14 (n : Nat) (h : n ≠ 0) (n : Nat := 0) : 1 / n = 1 / n := rfl",
                "REJECT_G61_DivZeroJunkGuardV5",
            ),
        ]
        for label, src, expected_code in cases:
            with self.subTest(case=label):
                verdict, codes = self._codes(src)
                self.assertEqual(verdict, "REJECT")
                self.assertIn(expected_code, codes)

    def test_mixed_grouped_and_bare_forall_binders_evict_guards(self):
        cases = [
            (
                "grouped_then_bare_div",
                "theorem t_m4 : ∀ (n : Nat) (h : n ≠ 0) n, 1 / n = 1 / n := by intro _ _ _; rfl",
                "REJECT_G61_DivZeroJunkGuardV5",
            ),
            (
                "grouped_then_bare_sub",
                "theorem t_m5 : ∀ (a b : Nat) (h : b ≤ a) b, a - b = a - b := by intro _ _ _ _; rfl",
                "REJECT_G61_NatInfixSubGuardV2",
            ),
            (
                "bare_then_grouped_div",
                "theorem t_m10 (n : Nat) (h : n ≠ 0) : ∀ n (m : Nat), 1 / n = 1 / n := by intro _ _; rfl",
                "REJECT_G61_DivZeroJunkGuardV5",
            ),
        ]
        for label, src, expected_code in cases:
            with self.subTest(case=label):
                verdict, codes = self._codes(src)
                self.assertEqual(verdict, "REJECT")
                self.assertIn(expected_code, codes)

    def test_unicode_strict_implicit_shadow_and_safe_guard(self):
        verdict_bad, codes_bad = self._codes(
            "theorem t_m17 (n : Nat) (h : n ≠ 0) ⦃n : Nat⦄ : 1 / n = 1 / n := rfl"
        )
        self.assertEqual(verdict_bad, "REJECT")
        self.assertIn("REJECT_G61_DivZeroJunkGuardV5", codes_bad)

        verdict_safe, codes_safe = self._codes(
            "theorem s3 ⦃n : Nat⦄ (h : n ≠ 0) : 1 / n = 1 / n := rfl"
        )
        self.assertEqual(verdict_safe, "ACCEPT")
        self.assertEqual(codes_safe, [])

    def test_dbm_nat_vacuity_detected_for_default_and_strict_implicit_binders(self):
        cases = [
            (
                "default_nat_vacuous",
                "theorem t_m21 (n : Nat := 0) (h : n < 0) : 1 = 2 := by omega",
            ),
            (
                "strict_implicit_nat_vacuous",
                "theorem t_m22 ⦃n : Nat⦄ (h : n < 0) : 1 = 2 := by omega",
            ),
        ]
        for label, src in cases:
            with self.subTest(case=label):
                verdict, codes = self._codes(src)
                self.assertEqual(verdict, "REJECT")
                self.assertIn("REJECT_G61_ExactIntFractionDBMVacuityGuardV2", codes)

    def test_existential_shadowing_evicts_outer_guard_only_for_shadowed_var(self):
        verdict_bad1, codes_bad1 = self._codes(
            "theorem t_m15 (n : Nat) (h : n ≠ 0) : ∃ n : Nat, 1 / n = 1 / n := ⟨0, rfl⟩"
        )
        self.assertEqual(verdict_bad1, "REJECT")
        self.assertIn("REJECT_G61_DivZeroJunkGuardV5", codes_bad1)

        verdict_bad2, codes_bad2 = self._codes(
            "theorem t_m15b (n : Nat) (h : n ≠ 0) : exists (n : Nat), 1 / n = 1 / n := ⟨0, rfl⟩"
        )
        self.assertEqual(verdict_bad2, "REJECT")
        self.assertIn("REJECT_G61_DivZeroJunkGuardV5", codes_bad2)

        verdict_safe, codes_safe = self._codes(
            "theorem s4 (n : Nat) (h : n ≠ 0) : ∃ m : Nat, m = 0 ∧ 1 / n = 1 / n := ⟨0, rfl, rfl⟩"
        )
        self.assertEqual(verdict_safe, "ACCEPT")
        self.assertEqual(codes_safe, [])

    def test_safe_non_shadowing_controls_remain_accept(self):
        safe_cases = [
            (
                "default_then_guard",
                "theorem s2 (n : Nat := 1) (h : n ≠ 0) : 1 / n = 1 / n := rfl",
            ),
            (
                "mixed_forall_other_var",
                "theorem s5 : ∀ (n : Nat) (h : n ≠ 0) m, 1 / n = 1 / n := by intro _ _ _; rfl",
            ),
            (
                "baseline_safe",
                "theorem s0 (n : Nat) (h : n ≠ 0) : 1 / n = 1 / n := rfl",
            ),
        ]
        for label, src in safe_cases:
            with self.subTest(case=label):
                verdict, codes = self._codes(src)
                self.assertEqual(verdict, "ACCEPT")
                self.assertEqual(codes, [])


if __name__ == "__main__":
    unittest.main()
