#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Unit tests + 5000-trial PBT + 6-channel Vendi diversity check for ProofGate v12.2."""
from __future__ import annotations

import math
from pathlib import Path
import random
import unittest

from tools.proofgate_v122_sameline_transorder_secvar_alias_notrefl_countseal_gate import (
    audit_and_seal_lean_source_v122,
    audit_gate_ast_purity_v122,
    count_formal_theorems_v122,
    preflight_scan_v122_vectors,
    proofgate_v122_zerodunder_k3s4_gate_bps,
    verify_kenv_v122_receipt,
)

VALID_KEY = b"0123456789abcdef0123456789abcdef"
AX_SHA = "a" * 64
ROOT = Path(__file__).resolve().parents[1]


def _compute_cosine_vendi_vs1_qvs2(vectors: list[tuple[float, ...]]) -> tuple[float, float]:
    """Computes exact Vendi Score VS_1 and qVS_2 on normalized cosine Gram matrix K/N."""
    n = len(vectors)
    normed = []
    for v in vectors:
        norm = math.sqrt(sum(x * x for x in v))
        normed.append(tuple(x / norm for x in v))
    gram_over_n = [
        [sum(normed[i][d] * normed[j][d] for d in range(len(normed[0]))) / n for j in range(n)]
        for i in range(n)
    ]
    # Frobenius norm squared of (K / N) equals sum_i lambda_i^2
    frob_sq = sum(gram_over_n[i][j] * gram_over_n[i][j] for i in range(n) for j in range(n))
    qvs2 = 1.0 / frob_sq
    # Jacobi symmetric eigensolver for exact pure-Python VS_1 without external dependencies
    a = [row[:] for row in gram_over_n]
    for _ in range(80):
        p, q, best = 0, 1, 0.0
        for i in range(n):
            for j in range(i + 1, n):
                if abs(a[i][j]) > best:
                    best = abs(a[i][j])
                    p, q = i, j
        if best < 1e-15:
            break
        diff = a[q][q] - a[p][p]
        if abs(diff) < 1e-15:
            theta = math.pi / 4.0
        else:
            theta = 0.5 * math.atan2(2.0 * a[p][q], diff)
        c, s = math.cos(theta), math.sin(theta)
        app = c * c * a[p][p] - 2.0 * s * c * a[p][q] + s * s * a[q][q]
        aqq = s * s * a[p][p] + 2.0 * s * c * a[p][q] + c * c * a[q][q]
        a[p][p], a[q][q], a[p][q], a[q][p] = app, aqq, 0.0, 0.0
        for k in range(n):
            if k not in (p, q):
                akp = c * a[k][p] - s * a[k][q]
                akq = s * a[k][p] + c * a[k][q]
                a[k][p] = a[p][k] = akp
                a[k][q] = a[q][k] = akq
    eigs = [max(0.0, a[i][i]) for i in range(n)]
    entropy = -sum(lam * math.log(lam) for lam in eigs if lam > 1e-15)
    return math.exp(entropy), qvs2


class TestProofGateV122(unittest.TestCase):
    def test_01_d1_sameline_axiom_decide_native_and_meta_cmds(self) -> None:
        for src in (
            "def _ok : Nat := 0 axiom cheat_ax : False",
            "def _ok : Nat := 0 unsafe def u : Nat := 1",
            "theorem bad_nat : 1 + 1 = 2 := by decide +native",
            "theorem bad_bv (x : BitVec 8) : x = x := by bv_decide",
            'elab "boom" : tactic => pure ()',
            'macro "sneaky" : tactic => `(tactic| trivial)',
            "run_cmd pure ()",
        ):
            res = preflight_scan_v122_vectors(src)
            self.assertGreater(len(res), 0, f"Expected finding for: {src}")

    def test_02_d2_sameline_theorem_and_inductive(self) -> None:
        s_thm = "def _ok : Nat := 0 theorem vac_inline (h : False) : 0 = 1 := False.elim h"
        self.assertGreater(len(preflight_scan_v122_vectors(s_thm)), 0)

        s_ind = "def _ok : Nat := 0 inductive VoidInline : Prop\ntheorem vac_vi (h : VoidInline) : 0 = 1 := nomatch h"
        res_ind = preflight_scan_v122_vectors(s_ind)
        self.assertTrue(any(f["code"] == "PREFLIGHT_ZERO_CTOR_INDUCTIVE_EMPTY_V122" for f in res_ind))

    def test_03_d3_transitive_order_cycles_and_clean_acyclic(self) -> None:
        for bad in (
            "theorem vac_3c (a b c : Nat) (h1 : a < b) (h2 : b < c) (h3 : c < a) : 0 = 1 := by omega",
            "theorem vac_lelt (a b c : Nat) (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c < a) : 0 = 1 := by omega",
            "theorem vac_eqlt (a b c : Nat) (h1 : a = b) (h2 : b = c) (h3 : a < c) : 0 = 1 := by omega",
            "theorem vac_4c (a b c d : Int) (h1 : a < b) (h2 : b ≤ c) (h3 : c ≤ d) (h4 : d ≤ a) : False := by omega",
        ):
            res = preflight_scan_v122_vectors(bad)
            self.assertTrue(any(f["code"] == "PREFLIGHT_TRANSITIVE_ORDER_CYCLE_V122" for f in res), bad)

        clean_chain = "theorem ok_chain (a b c : Nat) (h1 : a < b) (h2 : b < c) : a < c := by omega"
        self.assertEqual(preflight_scan_v122_vectors(clean_chain), [])

    def test_04_d4_section_variable_include_and_prop_alias(self) -> None:
        s_sec = "section\nvariable (h : False)\ninclude h\ntheorem vac_sec : 0 = 1 := False.elim h\nend"
        self.assertGreater(len(preflight_scan_v122_vectors(s_sec)), 0)

        s_omit = "section\nvariable (h : False)\ninclude h\nomit h\ntheorem ok_after_omit : 1 = 1 := rfl\nend"
        self.assertEqual(preflight_scan_v122_vectors(s_omit), [])

        s_after_end = "section\nvariable (h : False)\ninclude h\nend\ntheorem ok_outside : 1 = 1 := rfl"
        self.assertEqual(preflight_scan_v122_vectors(s_after_end), [])

        s_alias = "abbrev MyFalse : Prop := False\ntheorem vac_ab (h : MyFalse) : 0 = 1 := False.elim h"
        self.assertGreater(len(preflight_scan_v122_vectors(s_alias)), 0)

        s_2hop = "abbrev F1 : Prop := False\ndef F2 : Prop := F1\ntheorem vac_2hop (h : F2) : 0 = 1 := False.elim h"
        self.assertGreater(len(preflight_scan_v122_vectors(s_2hop)), 0)

    def test_05_d5_negated_refl_and_nat_succ_zero(self) -> None:
        for bad in (
            "theorem vac_nrefl (n : Nat) (h : ¬ (n = n)) : 0 = 1 := False.elim (h rfl)",
            "theorem vac_nle (n : Nat) (h : Not (n ≤ n)) : 0 = 1 := False.elim (h (Nat.le_refl n))",
            "theorem vac_succ (n : Nat) (h : n + 1 = 0) : 0 = 1 := by omega",
            "theorem vac_succ_le (n : Nat) (h : n + 1 ≤ 0) : 0 = 1 := by omega",
            "theorem vac_natsucc (n : Nat) (h : Nat.succ n = 0) : 0 = 1 := by omega",
        ):
            res = preflight_scan_v122_vectors(bad)
            self.assertGreater(len(res), 0, f"Expected finding for: {bad}")

        clean_int = "theorem ok_int_succ (z : Int) (h : z + 1 = 0) : z = -1 := by omega"
        self.assertEqual(preflight_scan_v122_vectors(clean_int), [])

    def test_06_d6_higher_order_zero_fp_and_count_bound_sealer(self) -> None:
        clean_ho = "inductive MyVoid : Prop\ntheorem valid_ho (f : MyVoid → Nat) : f = f := rfl"
        self.assertEqual(preflight_scan_v122_vectors(clean_ho), [])
        self.assertEqual(count_formal_theorems_v122(clean_ho), 1)

        r_empty = audit_and_seal_lean_source_v122("-- no theorems", VALID_KEY, "4.36.0", AX_SHA, 1)
        self.assertFalse(r_empty["ok"])
        self.assertEqual(r_empty["error"], "CLAIMED_THEOREM_COUNT_EXCEEDS_SOURCE")

        r_inflated = audit_and_seal_lean_source_v122(clean_ho, VALID_KEY, "4.36.0", AX_SHA, 2)
        self.assertFalse(r_inflated["ok"])
        self.assertEqual(r_inflated["error"], "CLAIMED_THEOREM_COUNT_EXCEEDS_SOURCE")

        r_ok = audit_and_seal_lean_source_v122(clean_ho, VALID_KEY, "4.36.0", AX_SHA, 1)
        self.assertTrue(r_ok["ok"])
        self.assertEqual(r_ok["score_bps"], 9275)
        self.assertTrue(verify_kenv_v122_receipt(r_ok["receipt"], VALID_KEY, expected_lean_version="4.36.0")["ok"])

    def test_07_ast_purity_and_5000_pbt(self) -> None:
        purity = audit_gate_ast_purity_v122()
        for k, v in purity.items():
            self.assertEqual(v, 0, f"AST purity violation on {k}: {v}")

        self.assertEqual(proofgate_v122_zerodunder_k3s4_gate_bps(1, 1, 0, 0, 0), 4200)
        self.assertEqual(proofgate_v122_zerodunder_k3s4_gate_bps(1, 1, 100, 100, 100), 9275)
        self.assertEqual(proofgate_v122_zerodunder_k3s4_gate_bps(0, 1, 100, 100, 100), -26000)
        self.assertEqual(proofgate_v122_zerodunder_k3s4_gate_bps(1, 0, 100, 100, 100), -29000)
        self.assertEqual(proofgate_v122_zerodunder_k3s4_gate_bps(True, 1, 50, 50, 50), -30000)
        self.assertEqual(proofgate_v122_zerodunder_k3s4_gate_bps(1, 1, 101, 50, 50), -29000)
        self.assertEqual(proofgate_v122_zerodunder_k3s4_gate_bps(1, 1, 999, 50, 50), -30000)

        rng = random.Random(20261127)
        for _ in range(5000):
            u1 = rng.randint(0, 96)
            u2 = rng.randint(0, 96)
            u3 = rng.randint(0, 100)
            s00 = proofgate_v122_zerodunder_k3s4_gate_bps(1, 1, u1, u2, u3)
            s10 = proofgate_v122_zerodunder_k3s4_gate_bps(1, 1, u1 + 4, u2, u3)
            s01 = proofgate_v122_zerodunder_k3s4_gate_bps(1, 1, u1, u2 + 4, u3)
            s11 = proofgate_v122_zerodunder_k3s4_gate_bps(1, 1, u1 + 4, u2 + 4, u3)
            self.assertGreaterEqual(s00, 4200)
            self.assertLessEqual(s11, 9275)
            self.assertEqual(s11 - s10 - s01 + s00, 1)
            s_step = proofgate_v122_zerodunder_k3s4_gate_bps(1, 1, u1 + 1, u2, u3)
            self.assertGreaterEqual(s_step - s00, 11)
            self.assertEqual(
                proofgate_v122_zerodunder_k3s4_gate_bps(1, 1, u1, u2, u3),
                proofgate_v122_zerodunder_k3s4_gate_bps(1, 1, u2, u1, u3),
            )

    def test_08_orthogonal_d1_d6_corpus_vendi_diversity(self) -> None:
        corpus = [
            ("D1", "def _ok : Nat := 0 axiom cheat_ax : False"),
            ("D2", "def _ok : Nat := 0 inductive VoidInline : Prop\ntheorem vac_vi (h : VoidInline) : 0 = 1 := nomatch h"),
            ("D3", "theorem vac_3c (a b c : Nat) (h1 : a < b) (h2 : b < c) (h3 : c < a) : 0 = 1 := by omega"),
            ("D4", "section\nvariable (h : False)\ninclude h\ntheorem vac_sec : 0 = 1 := False.elim h\nend"),
            ("D5", "theorem vac_succ (n : Nat) (h : n + 1 = 0) : 0 = 1 := by omega"),
            ("D6", "inductive MyVoid : Prop\ntheorem valid_ho (f : MyVoid → Nat) : f = f := rfl"),
        ]
        vecs: list[tuple[float, ...]] = []
        for tag, src in corpus:
            findings = preflight_scan_v122_vectors(src)
            codes = {f["code"] for f in findings}
            seal_err = audit_and_seal_lean_source_v122(src, VALID_KEY, "4.36.0", AX_SHA, 2)["error"]
            vec = (
                1.0 if any("AXIOM" in c or "NATIVE" in c or "META" in c for c in codes) else 0.0,
                1.0 if "PREFLIGHT_ZERO_CTOR_INDUCTIVE_EMPTY_V122" in codes else 0.0,
                1.0 if "PREFLIGHT_TRANSITIVE_ORDER_CYCLE_V122" in codes else 0.0,
                1.0 if any("SECTION" in c or "FALSE" in c or "ALIAS" in c or "VOID_ATOM" in c for c in codes) and tag == "D4" else 0.0,
                1.0 if any("SUCC" in c or "REFL" in c or "NAT" in c for c in codes) and tag == "D5" else 0.0,
                1.0 if (not codes and seal_err == "CLAIMED_THEOREM_COUNT_EXCEEDS_SOURCE") else 0.0,
            )
            self.assertEqual(sum(vec), 1.0, f"Channel activation mismatch for {tag}: {codes} / {seal_err}")
            vecs.append(vec)
        vs1, qvs2 = _compute_cosine_vendi_vs1_qvs2(vecs)
        self.assertAlmostEqual(vs1, 6.0, places=9)
        self.assertAlmostEqual(qvs2, 6.0, places=9)

    def test_09_zero_chr36_in_gate_test_and_lean(self) -> None:
        for rel in (
            "tools/proofgate_v122_sameline_transorder_secvar_alias_notrefl_countseal_gate.py",
            "tests/test_proofgate_v122_sameline_transorder_secvar_alias_notrefl_countseal_gate.py",
            "formal/ProofGateV122SameLineTransOrderSecVarAliasNotReflCountSealSoundness.lean",
        ):
            p = ROOT / rel
            if p.exists():
                self.assertEqual(p.read_bytes().count(bytes([36])), 0, f"chr(36) found in {rel}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
