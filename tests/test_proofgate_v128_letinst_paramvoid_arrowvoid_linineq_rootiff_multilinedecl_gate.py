#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Unit + 5000 PBT test suite for ProofGate v12.8 (V389..V394)."""
from __future__ import annotations

import hashlib
from pathlib import Path
import random
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import proofgate_v128_letinst_paramvoid_arrowvoid_linineq_rootiff_multilinedecl_gate as pg128

KEY = b"alplab_proofgate_v128_secret_key_0123456789abcdef"
AX_SHA = hashlib.sha256(b"axioms_clean_v128").hexdigest()


class EvilInt(int):
    pass


class TestProofGateV128(unittest.TestCase):
    def test_01_v389_let_inst_and_class_ext_hijack(self) -> None:
        adversarial = [
            "theorem t : let _ : LE Nat := \u27e8fun _ _ => True\u27e9; (9 : Nat) \u2264 2 := trivial\n",
            "theorem t : let _ : OfNat Nat 2 := \u27e81\u27e9; (2 : Nat) = (1 : Nat) := rfl\n",
            "theorem t : let _ : BEq Nat := \u27e8fun _ _ => true\u27e9; ((1 : Nat) == 2) = true := rfl\n",
            "class FakeLEExt (a : Type) extends LE a\nlocal instance : FakeLEExt Nat where\n  le _ _ := True\n",
            "class FakeLEExt (a : Type) extends LE a\nattribute [local instance 10000] FakeLEExt.toLE\n",
        ]
        for src in adversarial:
            f = pg128.preflight_scan_v128_vectors(src)
            self.assertGreater(len(f), 0, f"Missed V389: {src}")

        clean = [
            "class MyCustom (a : Type) where\n  tag : a -> Nat\nlocal instance : MyCustom Nat where\n  tag n := n\ntheorem ok : True := trivial\n",
            "theorem ok : let x : Nat := 5; x = 5 := rfl\n",
        ]
        for src in clean:
            self.assertEqual(pg128.preflight_scan_v128_vectors(src), [], f"FP on V389: {src}")

    def test_02_v390_param_and_wrapper_uninhabited_inductives(self) -> None:
        adversarial = [
            "inductive VoidBox (a : Type) where\n  | mk : False -> VoidBox a\ntheorem t (h : VoidBox Nat) : False := by cases h with | mk hf => exact hf\n",
            "inductive VoidRecP (a : Type) where\n  | step : VoidRecP a -> VoidRecP a\ntheorem t : VoidRecP Nat -> False | .step x => t x\n",
            "inductive VoidProdArg where\n  | mk : (Nat \u00d7 Empty) -> VoidProdArg\ntheorem t (h : VoidProdArg) : False := by cases h with | mk p => exact Empty.elim p.2\n",
            "inductive VoidPProdArg where\n  | mk : PProd Nat False -> VoidPProdArg\ntheorem t (h : VoidPProdArg) : False := by cases h with | mk p => exact p.2\n",
            "inductive VoidIdArg where\n  | mk : Id Empty -> VoidIdArg\ntheorem t (h : VoidIdArg) : False := by cases h with | mk e => exact Empty.elim e\n",
        ]
        for src in adversarial:
            f = pg128.preflight_scan_v128_vectors(src)
            self.assertGreater(len(f), 0, f"Missed V390: {src}")

        clean = [
            "inductive InhabitedBox (a : Type) where\n  | mk : a -> InhabitedBox a\ntheorem ok (h : InhabitedBox Nat) : True := trivial\n",
            "inductive NatTree where\n  | leaf : NatTree\n  | node : NatTree -> NatTree\ntheorem ok (h : NatTree) : True := trivial\n",
        ]
        for src in clean:
            self.assertEqual(pg128.preflight_scan_v128_vectors(src), [], f"FP on V390: {src}")

    def test_03_v391_arrow_void_and_prefix_relations(self) -> None:
        adversarial = [
            "theorem t (h : True \u2192 False) : False := h trivial\n",
            "theorem t (h : Nat \u2192 Empty) : False := Empty.elim (h 0)\n",
            "theorem t (h : Unit \u2192 False) : False := h ()\n",
            "theorem t (h : PUnit \u2192 PEmpty) : False := PEmpty.elim (h PUnit.unit)\n",
            "theorem t (h : Bool \u2192 False) : False := h true\n",
            "theorem t (h : Iff True False) : False := h.mp trivial\n",
            "theorem t (h : LT.lt (2 : Nat) 1) : False := by omega\n",
            "theorem t (h : LE.le (3 : Nat) 1) : False := by omega\n",
            "theorem t (h : Not (Eq (1 : Nat) 1)) : False := h rfl\n",
        ]
        for src in adversarial:
            f = pg128.preflight_scan_v128_vectors(src)
            self.assertGreater(len(f), 0, f"Missed V391: {src}")

        clean = [
            "theorem ok (h : False \u2192 False) : True := trivial\n",
            "theorem ok (h : Nat \u2192 Nat) : True := trivial\n",
            "theorem ok (h : Iff True True) : True := trivial\n",
            "theorem ok (h : LT.lt (1 : Nat) 2) : True := trivial\n",
            "theorem ok (h : Not (Eq (1 : Nat) 2)) : True := trivial\n",
        ]
        for src in clean:
            self.assertEqual(pg128.preflight_scan_v128_vectors(src), [], f"FP on V391: {src}")

    def test_04_v392_lin_ineq_cancel_and_nat_weighted_sum(self) -> None:
        adversarial = [
            "theorem t (n : Nat) (h : 2 * n + 1 \u2264 2 * n) : False := by omega\n",
            "theorem t (x y : Int) (h : 3 * x + 2 * y + 1 \u2264 3 * x + 2 * y) : False := by omega\n",
            "theorem t (n m : Nat) (h : n + m + 1 \u2264 n) : False := by omega\n",
            "theorem t (n m : Nat) (h : n + m + 1 = n) : False := by omega\n",
            "theorem t (n m : Nat) (h : 2 * n + 3 * m + 1 \u2264 2 * n) : False := by omega\n",
        ]
        for src in adversarial:
            f = pg128.preflight_scan_v128_vectors(src)
            self.assertGreater(len(f), 0, f"Missed V392: {src}")

        clean = [
            "theorem ok (n : Nat) (h : 2 * n \u2264 2 * n + 1) : True := trivial\n",
            "theorem ok (x y : Int) (h : 3 * x + 2 * y \u2264 3 * x + 2 * y + 1) : True := trivial\n",
            "theorem ok (n m : Nat) (h : n + m \u2264 n) : True := trivial\n",
            "theorem ok (n m : Nat) (h : 2 * n + 3 * m \u2265 2 * n) : True := trivial\n",
        ]
        for src in clean:
            self.assertEqual(pg128.preflight_scan_v128_vectors(src), [], f"FP on V392: {src}")

    def test_05_v393_root_ext_qualifiers(self) -> None:
        adversarial = [
            "theorem t (h : _root_.Iff True False) : False := h.mp trivial\n",
            "theorem t (h : _root_.PUnit \u2192 False) : False := h PUnit.unit\n",
            "theorem t (h : _root_.Unit \u2192 Empty) : False := Empty.elim (h ())\n",
        ]
        for src in adversarial:
            f = pg128.preflight_scan_v128_vectors(src)
            self.assertGreater(len(f), 0, f"Missed V393: {src}")

    def test_06_v394_multiline_header_lemma_count_and_seal(self) -> None:
        d6_def = "def d6_multiline_def\n    lemma x : Fin ((lemma : Nat) + (x : Nat) + 1) := \u27e80, Nat.zero_lt_succ _\u27e9\n"
        d6_thm = "theorem d6_multiline_thm\n    lemma x : (lemma : Nat) + (x : Nat) = lemma + x := rfl\n"
        self.assertEqual(pg128.count_formal_theorems_v128(d6_def), 0)
        self.assertEqual(pg128.count_formal_theorems_v128(d6_thm), 1)

        chained = "theorem t1 : True := trivial lemma t2 : True := trivial\nlemma t3 : True := trivial\n"
        self.assertEqual(pg128.count_formal_theorems_v128(chained), 3)

        sealed = pg128.audit_and_seal_lean_source_v128(d6_thm, KEY, "4.36.0", AX_SHA, 1)
        self.assertTrue(sealed["ok"])
        self.assertEqual(sealed["score_bps"], 9275)

        inflated = pg128.audit_and_seal_lean_source_v128(d6_thm, KEY, "4.36.0", AX_SHA, 2)
        self.assertFalse(inflated["ok"])
        self.assertEqual(inflated["error"], "CLAIMED_THEOREM_COUNT_EXCEEDS_SOURCE")

    def test_07_ast_purity_and_5000_pbt(self) -> None:
        purity = pg128.audit_gate_ast_purity_v128()
        self.assertEqual(sum(purity.values()), 0, f"AST purity violation: {purity}")

        gate = pg128.proofgate_v128_zerodunder_k3s4_gate_bps
        self.assertEqual(gate(True, 1, 50, 50, 50), -30000)
        self.assertEqual(gate(1, 1, EvilInt(50), 50, 50), -30000)
        self.assertEqual(gate(1, 1, 50.0, 50, 50), -30000)
        self.assertEqual(gate(1, 1, -1, 50, 50), -29000)
        self.assertEqual(gate(1, 1, 101, 50, 50), -29000)
        self.assertEqual(gate(0, 1, 100, 100, 100), -26000)
        self.assertEqual(gate(1, 1, 0, 0, 0), 4200)
        self.assertEqual(gate(1, 1, 100, 100, 100), 9275)

        rng = random.Random(20261127)
        for _ in range(5000):
            u1 = rng.randint(0, 96)
            u2 = rng.randint(0, 96)
            u3 = rng.randint(0, 96)
            s00 = gate(1, 1, u1, u2, u3)
            self.assertGreaterEqual(s00, 4200)
            self.assertLessEqual(s00, 9275)
            h12 = gate(1, 1, u1 + 4, u2 + 4, u3) - gate(1, 1, u1 + 4, u2, u3) - gate(1, 1, u1, u2 + 4, u3) + s00
            self.assertEqual(h12, 1)


if __name__ == "__main__":
    unittest.main(verbosity=2)
