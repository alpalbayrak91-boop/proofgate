# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Regression & property-based tests for ProofGate PG-35 B1 v2.1 (PG35-B1a..d)."""
from __future__ import annotations

import unittest

from proofgate import pg35_cross_version_axiom_dag_auditor as pg35


class TestPg35B1V21AlphaHardening(unittest.TestCase):
    def test_b1a_qualified_suffix_preserved_and_dot_projection_renamed(self) -> None:
        got = pg35.canonicalize_type_alpha("(zero : Nat) : zero = Nat.zero")
        self.assertEqual(got, "(__alpha_0 : Nat) : __alpha_0 = Nat.zero")
        got_proj = pg35.canonicalize_type_alpha("(zero : Nat) : zero.succ = Nat.zero.succ")
        self.assertEqual(got_proj, "(__alpha_0 : Nat) : __alpha_0.succ = Nat.zero.succ")
        got_align = pg35.canonicalize_type_alpha(
            "(x : OldAlias) : x = Other.OldAlias",
            trusted_align_map={"OldAlias": "NewAlias"},
        )
        self.assertEqual(got_align, "(__alpha_0 : NewAlias) : __alpha_0 = Other.OldAlias")

    def test_b1b_forall_ascii_and_unicode_canonical_equivalence(self) -> None:
        c_ascii = pg35.canonicalize_type_alpha("forall a : Nat, a = a")
        c_uni = pg35.canonicalize_type_alpha("∀ b : Nat, b = b")
        self.assertEqual(c_ascii, c_uni)
        self.assertEqual(c_ascii, "∀ __alpha_0 : Nat, __alpha_0 = __alpha_0")
        # Idempotence
        self.assertEqual(pg35.canonicalize_type_alpha(c_ascii), c_ascii)

    def test_b1c_prime_suffixed_binders_alpha_equivalent(self) -> None:
        c_prime = pg35.canonicalize_type_alpha("(x' : Nat) (y'' : Nat) : x' + y'' = y'' + x'")
        c_plain = pg35.canonicalize_type_alpha("(a : Nat) (b : Nat) : a + b = b + a")
        self.assertEqual(c_prime, c_plain)
        self.assertEqual(c_prime, "(__alpha_0 : Nat) (__alpha_1 : Nat) : __alpha_0 + __alpha_1 = __alpha_1 + __alpha_0")

    def test_b1d_free_alpha0_capture_tautology_attack_blocked(self) -> None:
        orig = pg35.canonicalize_type_alpha("(x : Nat) : x = __alpha_0")
        taut = pg35.canonicalize_type_alpha("(x : Nat) : x = x")
        self.assertNotEqual(orig, taut)
        self.assertEqual(orig, "(__alpha_1 : Nat) : __alpha_1 = __alpha_0")
        # Alpha-equivalent expressions with the same free __alpha_0 still match
        alpha_eq = pg35.canonicalize_type_alpha("(y : Nat) : y = __alpha_0")
        self.assertEqual(orig, alpha_eq)
        # Bound __alpha_0 (not free) still alpha-matches (u : Nat) : u = u
        self.assertEqual(
            pg35.canonicalize_type_alpha("(__alpha_0 : Nat) : __alpha_0 = __alpha_0"),
            taut,
        )
        # End-to-end M5 hybrid gate must raise TYPE_SIGNATURE_DRIFT alarm
        old_s = pg35.ArchiveSnapshot("v4.28.0", {"T": pg35.ConstNode("T", "theorem", "(x : Nat) : x = __alpha_0")})
        new_s = pg35.ArchiveSnapshot("v4.36.0", {"T": pg35.ConstNode("T", "theorem", "(x : Nat) : x = x")})
        res = pg35.run_m5_proofgate_pg35_hybrid(old_s, new_s, "T")
        self.assertTrue(res["alarm"])
        self.assertIn("TYPE_SIGNATURE_DRIFT:T->T", res["reasons"])

    def test_b1d_pbt_1000_free_alpha_collisions(self) -> None:
        for k in range(1000):
            free_tok = f"__alpha_{k % 7}"
            e_free = f"(v_{k} : Nat) (w_{k}' : Nat) : v_{k} = {free_tok} \\land w_{k}' = Nat.v_{k}"
            e_taut = f"(v_{k} : Nat) (w_{k}' : Nat) : v_{k} = v_{k} \\land w_{k}' = Nat.v_{k}"
            c_free = pg35.canonicalize_type_alpha(e_free)
            c_taut = pg35.canonicalize_type_alpha(e_taut)
            self.assertNotEqual(c_free, c_taut)
            self.assertIn(f"Nat.v_{k}", c_free)

    def test_existing_pg35_self_test_and_48_benchmark_pass(self) -> None:
        st = pg35.run_self_test()
        self.assertTrue(st["all_pass"])
        rep = pg35.evaluate_pg35_benchmark()
        m5 = rep["methods"]["M5_PROOFGATE_PG35_HYBRID"]["overall"]
        self.assertEqual(m5["fp"], 0)
        self.assertEqual(m5["fn"], 0)
        self.assertEqual(m5["f1"], 1.0)


if __name__ == "__main__":
    unittest.main()
