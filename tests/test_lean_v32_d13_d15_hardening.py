# SPDX-License-Identifier: MIT
"""Zero-dependency stdlib unittest suite for LeanGate v3.2.0 Hardened D13-D15 closures."""
from __future__ import annotations

import pathlib
import unittest

from proofgate.lean_v3_hardened_gate import check_lean_source_v3


class TestLeanGateV32D13D15Hardening(unittest.TestCase):
    """Adversarial D13-D15 closure tests, clean negative controls, and self-dogfooding."""

    def test_d13_param_abbrev_vacuity_rejected(self) -> None:
        src = (
            "set_option autoImplicit false\n"
            "abbrev ParamBot (_n : Nat) : Prop := False\n"
            "theorem fake_d13 (h : ParamBot 0) : 1 = 2 := False.elim h\n"
            "#print axioms fake_d13\n"
        )
        res = check_lean_source_v3(src, strict=True, check_g30_junk_guards=True, check_g30_polarity_junk=True)
        self.assertEqual(res.verdict, "REJECT")
        self.assertEqual(res.gate_bps, -27200)
        self.assertTrue(res.d1_d6_flags["D4_abbrev_alias_vacuity"])
        self.assertIn("REJECT_UNINHABITED_ALIAS_VACUITY", res.violations)

    def test_d14_dot_notation_div_mod_zero_rejected(self) -> None:
        for snippet in (
            "theorem fake_d14a : (1 : Nat).div 0 = 0 := rfl\n#print axioms fake_d14a\n",
            "theorem fake_d14b : (1 : Nat).mod 0 = 1 := rfl\n#print axioms fake_d14b\n",
        ):
            src = "set_option autoImplicit false\n" + snippet
            res = check_lean_source_v3(src, strict=True, check_g30_junk_guards=True, check_g30_polarity_junk=True)
            self.assertEqual(res.verdict, "REJECT", snippet)
            self.assertEqual(res.gate_bps, -27200, snippet)
            self.assertTrue(res.d1_d6_flags["D6_g30_prefix_div_inv"], snippet)
            self.assertIn("REJECT_G30_PREFIX_DIVZERO", res.violations, snippet)

    def test_d15_typeclass_div_mod_zero_rejected(self) -> None:
        for snippet in (
            "theorem fake_d15a : Div.div (1 : Nat) 0 = 0 := rfl\n#print axioms fake_d15a\n",
            "theorem fake_d15b : Mod.mod (1 : Nat) 0 = 1 := rfl\n#print axioms fake_d15b\n",
        ):
            src = "set_option autoImplicit false\n" + snippet
            res = check_lean_source_v3(src, strict=True, check_g30_junk_guards=True, check_g30_polarity_junk=True)
            self.assertEqual(res.verdict, "REJECT", snippet)
            self.assertEqual(res.gate_bps, -27200, snippet)
            self.assertTrue(res.d1_d6_flags["D6_g30_prefix_div_inv"], snippet)
            self.assertIn("REJECT_G30_PREFIX_DIVZERO", res.violations, snippet)

    def test_clean_param_abbrev_accepted(self) -> None:
        src = (
            "set_option autoImplicit false\n"
            "abbrev SameNat (n : Nat) : Prop := n = n\n"
            "theorem ok_pabbrev (n : Nat) (h : SameNat n) : n = n := h\n"
            "#print axioms ok_pabbrev\n"
        )
        res = check_lean_source_v3(src, strict=True, check_g30_junk_guards=True, check_g30_polarity_junk=True)
        self.assertEqual(res.verdict, "ACCEPT", res.violations)
        self.assertEqual(res.gate_bps, 65400)

    def test_clean_guarded_dot_div_and_class_div_accepted(self) -> None:
        src = (
            "set_option autoImplicit false\n"
            "theorem ok_dot_div (a b : Nat) (hb : b > 0) : a.div b = Div.div a b := by\n"
            "  have _ := hb\n"
            "  rfl\n"
            "#print axioms ok_dot_div\n"
        )
        res = check_lean_source_v3(src, strict=True, check_g30_junk_guards=True, check_g30_polarity_junk=True)
        self.assertEqual(res.verdict, "ACCEPT", res.violations)
        self.assertEqual(res.gate_bps, 65400)

    def test_self_dogfood_v32_soundness_lean_file(self) -> None:
        repo_root = pathlib.Path(__file__).resolve().parent.parent
        lean_path = repo_root / "formal" / "ProofGateLeanV32D13D15Soundness.lean"
        src = lean_path.read_text(encoding="utf-8")
        res = check_lean_source_v3(src, strict=True, check_g30_junk_guards=True, check_g30_polarity_junk=True)
        self.assertEqual(res.verdict, "ACCEPT", res.violations)
        self.assertEqual(res.gate_bps, 65400)
        self.assertEqual(res.cov_bps, 10000)


if __name__ == "__main__":
    unittest.main()
