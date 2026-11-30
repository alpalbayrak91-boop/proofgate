#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Unit + 5000 PBT test suite for ProofGate v12.7 (V126-D1..D6 / V383..V388 closure)."""
from __future__ import annotations

import hashlib
import random
import unittest

from tools.proofgate_v127_arrowalias_indctor_prefixlogic_diffdbm_rootext_paramlemma_gate import (
    audit_and_seal_lean_source_v127,
    audit_gate_ast_purity_v127,
    count_formal_theorems_v127,
    preflight_scan_v127_vectors,
    proofgate_v127_zerodunder_k3s4_gate_bps,
)

SECRET_KEY = b"alplab_proofgate_v127_test_key_0123456789abcdef"
AXIOMS_SHA = hashlib.sha256(b"propext,Classical.choice,Quot.sound").hexdigest()


class TestProofGateV127(unittest.TestCase):
    def test_01_v383_arrow_alias_and_indirect_core_hijack(self) -> None:
        bad_cases = [
            "abbrev MyLEFunD1 : Type -> Type := LE\nlocal instance (priority := high) : MyLEFunD1 Nat where\n  le _ _ := True\ntheorem t : (5 : Nat) <= 3 := trivial",
            "@[instance_reducible] def mkFakeLED1 := ({ le := fun (_ _ : Nat) => True } : LE Nat)\n@[instance_reducible] def indirectLED1 := mkFakeLED1\nattribute [local instance 10000] indirectLED1\ntheorem t : (5 : Nat) <= 3 := trivial",
            "@[instance_reducible] def mkFakeLED1c := ({ le := fun (_ _ : Nat) => True } : LE Nat)\n@[instance_reducible, local instance 10000] def indirectInlineD1c := mkFakeLED1c\ntheorem t : (5 : Nat) <= 3 := trivial",
        ]
        for src in bad_cases:
            findings = preflight_scan_v127_vectors(src)
            self.assertTrue(any(f["id"] == "V383" for f in findings), f"Missed V383: {src}")

        clean_custom = (
            "structure MyScore where val : Nat\n"
            "local instance : LE MyScore where le a b := a.val <= b.val\n"
            "def plainHelper (x : Nat) : Nat := x + 1\n"
            "theorem ok (x : Nat) : plainHelper x = x + 1 := rfl"
        )
        self.assertEqual(preflight_scan_v127_vectors(clean_custom), [])

    def test_02_v384_uninhabited_inductive_ctors_and_lfp(self) -> None:
        bad_cases = [
            "inductive VoidWrapD2 : Prop where\n  | mk : False -> VoidWrapD2\ntheorem t (h : VoidWrapD2) : 1 = 2 := by cases h with | mk hf => exact False.elim hf",
            "inductive VoidRecD2 : Type where\n  | step : VoidRecD2 -> VoidRecD2\ntheorem t (h : VoidRecD2) : 1 = 2 := by exact False.elim (by cases h)",
            "inductive VoidCtorMultiD2 : Type where\n  | mk (x : Nat) (h : Empty) : VoidCtorMultiD2\ntheorem t (h : VoidCtorMultiD2) : 1 = 2 := by cases h with | mk _ he => exact Empty.elim he",
        ]
        for src in bad_cases:
            findings = preflight_scan_v127_vectors(src)
            self.assertTrue(any(f["id"] == "V384" for f in findings), f"Missed V384: {src}")

        clean_tree = (
            "inductive NatTree where\n"
            "  | leaf : NatTree\n"
            "  | node : NatTree -> NatTree\n"
            "theorem ok (t : NatTree) : t = t := rfl"
        )
        self.assertEqual(preflight_scan_v127_vectors(clean_tree), [])

    def test_03_v385_prefix_logic_and_id_thunk_wrappers(self) -> None:
        bad_cases = [
            "theorem t (h : And False True) : 1 = 2 := False.elim h.1",
            "theorem t (h : Or False (1 = 2)) : 1 = 2 := by cases h with | inl hf => exact False.elim hf | inr he => exact he",
            "theorem t (h : Eq 1 2) : 1 = 2 := h",
            "theorem t (h : Ne 1 1) : 1 = 2 := False.elim (h rfl)",
            "theorem t (h : Id Empty) : 1 = 2 := Empty.elim h",
            "theorem t (h : Thunk Empty) : 1 = 2 := Empty.elim h.get",
        ]
        for src in bad_cases:
            findings = preflight_scan_v127_vectors(src)
            self.assertTrue(len(findings) > 0, f"Missed V385: {src}")

        clean_cases = [
            "theorem ok1 (h : Or True False) : True := trivial",
            "theorem ok2 (h : Id Nat) : h = h := rfl",
            "theorem ok3 (h : Thunk Nat) : h.get = h.get := rfl",
            "theorem ok4 (h : Eq 1 1) : True := trivial",
            "theorem ok5 (h : Ne 1 2) : True := trivial",
        ]
        for src in clean_cases:
            self.assertEqual(preflight_scan_v127_vectors(src), [], f"FP on clean: {src}")

    def test_04_v386_diff_dbm_linear_gcd_and_nat_subsum(self) -> None:
        bad_cases = [
            "theorem t (x y : Int) (h1 : x - y <= -1) (h2 : y - x <= 0) : 1 = 2 := by omega",
            "theorem t (x y z : Int) (h1 : x - y <= 1) (h2 : y - z <= 1) (h3 : z - x <= -3) : 1 = 2 := by omega",
            "theorem t (n m : Nat) (h : 2 * n + 1 = 2 * m) : 1 = 2 := by omega",
            "theorem t (n m : Int) (h : 2 * n + 2 * m = 1) : 1 = 2 := by omega",
            "theorem t (n m : Nat) (h : n + m < n) : 1 = 2 := by omega",
        ]
        for src in bad_cases:
            findings = preflight_scan_v127_vectors(src)
            self.assertTrue(any(f["id"] == "V386" for f in findings), f"Missed V386: {src}")

        clean_cases = [
            "theorem ok1 (x y : Int) (h1 : x - y <= 1) (h2 : y - x <= 1) : x = x := rfl",
            "theorem ok2 (n m : Int) (h : 2 * n + 2 * m = 4) : n + m = 2 := by omega",
            "theorem ok3 (n m : Nat) (h : n <= n + m) : n = n := rfl",
        ]
        for src in clean_cases:
            self.assertEqual(preflight_scan_v127_vectors(src), [], f"FP on clean: {src}")

    def test_05_v387_extended_root_qualifiers(self) -> None:
        bad_cases = [
            "theorem t (h : _root_.Not True) : 1 = 2 := False.elim (h trivial)",
            "theorem t (h : _root_.And False True) : 1 = 2 := False.elim h.1",
            "theorem t (h : _root_.Eq 1 2) : 1 = 2 := h",
            "theorem t (h : _root_.Id Empty) : 1 = 2 := Empty.elim h",
            "theorem t (h : _root_.Thunk Empty) : 1 = 2 := Empty.elim h.get",
        ]
        for src in bad_cases:
            findings = preflight_scan_v127_vectors(src)
            self.assertTrue(len(findings) > 0, f"Missed V387: {src}")

    def test_06_v388_param_lemma_count_and_sealing(self) -> None:
        self.assertEqual(count_formal_theorems_v127("def d6DefParam lemma x : Fin ((lemma : Nat) + x + 1) := 0"), 0)
        self.assertEqual(count_formal_theorems_v127("def d6DefParam2 a lemma b : Fin ((a : Nat) + lemma + b + 1) := 0"), 0)
        self.assertEqual(count_formal_theorems_v127("theorem d6ThmParam lemma x : (lemma : Nat) + x = x + lemma := Nat.add_comm lemma x"), 1)
        self.assertEqual(count_formal_theorems_v127("theorem a : True := trivial lemma b : True := trivial"), 2)

        clean_src = "theorem d6ThmParam lemma x : (lemma : Nat) + x = x + lemma := Nat.add_comm lemma x"
        res_fail = audit_and_seal_lean_source_v127(clean_src, SECRET_KEY, "4.36.0", AXIOMS_SHA, 2)
        self.assertFalse(res_fail["ok"])
        self.assertEqual(res_fail["error"], "CLAIMED_THEOREM_COUNT_EXCEEDS_SOURCE")

        res_ok = audit_and_seal_lean_source_v127(clean_src, SECRET_KEY, "4.36.0", AXIOMS_SHA, 1)
        self.assertTrue(res_ok["ok"])
        self.assertEqual(res_ok["score_bps"], 9275)

    def test_07_ast_purity_and_5000_pbt_gate(self) -> None:
        purity = audit_gate_ast_purity_v127()
        for k, v in purity.items():
            self.assertEqual(v, 0, f"AST purity violation {k}={v}")

        self.assertEqual(proofgate_v127_zerodunder_k3s4_gate_bps(True, 1, 100, 100, 100), -30000)
        self.assertEqual(proofgate_v127_zerodunder_k3s4_gate_bps(1, 0, 100, 100, 100), -29000)
        self.assertEqual(proofgate_v127_zerodunder_k3s4_gate_bps(0, 1, 100, 100, 100), -26000)
        self.assertEqual(proofgate_v127_zerodunder_k3s4_gate_bps(1, 1, 0, 0, 0), 4200)
        self.assertEqual(proofgate_v127_zerodunder_k3s4_gate_bps(1, 1, 100, 100, 100), 9275)

        rng = random.Random(127001)
        for _ in range(5000):
            u1 = rng.randint(0, 96)
            u2 = rng.randint(0, 96)
            u3 = rng.randint(0, 96)
            val = proofgate_v127_zerodunder_k3s4_gate_bps(1, 1, u1, u2, u3)
            self.assertGreaterEqual(val, 4200)
            self.assertLessEqual(val, 9275)
            h12 = (
                proofgate_v127_zerodunder_k3s4_gate_bps(1, 1, u1 + 4, u2 + 4, u3)
                - proofgate_v127_zerodunder_k3s4_gate_bps(1, 1, u1 + 4, u2, u3)
                - proofgate_v127_zerodunder_k3s4_gate_bps(1, 1, u1, u2 + 4, u3)
                + val
            )
            self.assertEqual(h12, 1)


if __name__ == "__main__":
    unittest.main(verbosity=2)
