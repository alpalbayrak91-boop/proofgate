# SPDX-License-Identifier: MIT
"""Comprehensive unit tests for shadow_lifting_vacuity_gate (>= 35 tests, python3 -O safe)."""
from __future__ import annotations

import ast
import json
import unittest
from pathlib import Path

try:
    from proofgate import shadow_lifting_vacuity_gate as gate
except ImportError:
    import shadow_lifting_vacuity_gate as gate


class TestCommentAndStringStripping(unittest.TestCase):
    def test_01_strip_line_comment(self) -> None:
        src = "theorem t (a b : Nat) -- b <= a\n  : a - b = 0 := by rfl"
        out = gate.strip_lean_comments_and_strings(src)
        self.assertNotIn("b <= a", out)
        self.assertEqual(src.count("\n"), out.count("\n"))

    def test_02_strip_block_comment(self) -> None:
        src = "theorem t /- (h : b <= a) -/ (a b : Nat) : a - b = 0 := by rfl"
        out = gate.strip_lean_comments_and_strings(src)
        self.assertNotIn("b <= a", out)

    def test_03_strip_nested_block_comment(self) -> None:
        src = "theorem t /- outer /- inner b <= a -/ still comment -/ (a b : Nat) : a - b = 0 := by rfl"
        out = gate.strip_lean_comments_and_strings(src)
        self.assertNotIn("b <= a", out)
        self.assertNotIn("outer", out)
        self.assertNotIn("still comment", out)

    def test_04_strip_docstring(self) -> None:
        src = "/-- Fake guard: 0 < b ∧ b ∣ a -/\ntheorem t (a b : Nat) : a / b = 0 := by rfl"
        out = gate.strip_lean_comments_and_strings(src)
        self.assertNotIn("0 < b", out)
        self.assertEqual(src.count("\n"), out.count("\n"))

    def test_05_strip_string_literal(self) -> None:
        src = 'theorem t (a b : Nat) : "b <= a" = "" -> a - b = 0 := by rfl'
        out = gate.strip_lean_comments_and_strings(src)
        self.assertNotIn("b <= a", out)

    def test_06_strip_escaped_quote_in_string(self) -> None:
        src = r'theorem t (a b : Nat) : "escaped \" b <= a" = "" -> a - b = 0 := by rfl'
        out = gate.strip_lean_comments_and_strings(src)
        self.assertNotIn("b <= a", out)

    def test_07_preserve_line_numbers_multiline_block(self) -> None:
        src = "/* not lean */\n/-\nline3\nline4\n-/\ntheorem foo (a b : Nat) : a - b = 0 := by rfl"
        decls = gate.extract_declarations(src)
        self.assertEqual(len(decls), 1)
        self.assertEqual(decls[0].start_line, 6)

    def test_08_fake_guard_in_comment_cannot_bypass_c1(self) -> None:
        src = "theorem bypass (a b : Nat) /- (h : b ≤ a) -/ : a - b + b = a := by sorry"
        res = gate.scan_lean_source(src)
        self.assertFalse(res["passed"])
        self.assertEqual(res["findings"][0]["rule_id"], "SL-C1-NAT-SUB")

    def test_09_fake_guard_in_line_comment_cannot_bypass_c2(self) -> None:
        src = "theorem bypass2 (a b : Nat) -- (hb : 0 < b) (hd : b ∣ a)\n : (a / b) * b = a := by sorry"
        res = gate.scan_lean_source(src)
        self.assertFalse(res["passed"])
        self.assertEqual(res["findings"][0]["rule_id"], "SL-C2-NAT-DIV")

    def test_10_fake_theorem_in_comment_ignored(self) -> None:
        src = "/- theorem fake (a b : Nat) : a - b = 0 := by sorry -/\ntheorem real (a b : Nat) (h : b ≤ a) : a - b + b = a := by rfl"
        res = gate.scan_lean_source(src)
        self.assertTrue(res["passed"])
        self.assertEqual(res["declarations_scanned"], 1)


class TestC1NatSub(unittest.TestCase):
    def test_11_c1_unguarded_binary(self) -> None:
        src = "theorem sub_bug (a b : Nat) : a - b + b = a := by sorry"
        res = gate.scan_lean_source(src)
        self.assertFalse(res["passed"])
        f = res["findings"][0]
        self.assertEqual(f["rule_id"], "SL-C1-NAT-SUB")
        self.assertEqual(f["witness"]["domain_bound"], 2)
        self.assertEqual(f["witness"]["assignment"], {"a": 0, "b": 1})

    def test_12_c1_guarded_unicode(self) -> None:
        src = "theorem sub_ok (a b : ℕ) (h : b ≤ a) : a - b + b = a := by rfl"
        res = gate.scan_lean_source(src)
        self.assertTrue(res["passed"])

    def test_13_c1_guarded_ascii(self) -> None:
        src = "theorem sub_ok2 (a b : Nat) (h : b <= a) : a - b + b = a := by rfl"
        res = gate.scan_lean_source(src)
        self.assertTrue(res["passed"])

    def test_14_c1_guarded_reversed(self) -> None:
        src = "theorem sub_ok3 (a b : Nat) (h : a >= b) : a - b + b = a := by rfl"
        res = gate.scan_lean_source(src)
        self.assertTrue(res["passed"])

    def test_15_c1_chained_weak_guard_rejected(self) -> None:
        src = "theorem chain_bad (a b c : Nat) (h : b ≤ a) : (a - b) - c + b + c = a := by sorry"
        res = gate.scan_lean_source(src)
        self.assertFalse(res["passed"])
        f = res["findings"][0]
        self.assertEqual(f["rule_id"], "SL-C1-NAT-SUB")
        self.assertIn("b + c <= a", f["missing_guard"])
        self.assertIsNotNone(f["witness"])

    def test_16_c1_chained_flat_weak_guard_rejected(self) -> None:
        src = "theorem chain_flat (a b c : Nat) (h : b ≤ a) : a - b - c = 0 := by sorry"
        res = gate.scan_lean_source(src)
        self.assertFalse(res["passed"])
        self.assertEqual(res["findings"][0]["missing_guard"], "b + c <= a")

    def test_17_c1_chained_strong_guard_passes(self) -> None:
        src = "theorem chain_ok (a b c : Nat) (h : b + c ≤ a) : (a - b) - c + b + c = a := by rfl"
        res = gate.scan_lean_source(src)
        self.assertTrue(res["passed"])

    def test_18_c1_chained_paired_guard_passes(self) -> None:
        src = "theorem chain_ok2 (a b c : Nat) (h1 : b ≤ a) (h2 : c ≤ a - b) : (a - b) - c + b + c = a := by rfl"
        res = gate.scan_lean_source(src)
        self.assertTrue(res["passed"])


class TestC2NatDiv(unittest.TestCase):
    def test_19_c2_unguarded_div(self) -> None:
        src = "theorem div_bad (a b : Nat) : (a / b) * b = a := by sorry"
        res = gate.scan_lean_source(src)
        self.assertFalse(res["passed"])
        f = res["findings"][0]
        self.assertEqual(f["rule_id"], "SL-C2-NAT-DIV")
        self.assertEqual(f["witness"]["domain_bound"], 1)

    def test_20_c2_nonzero_only_still_rejected(self) -> None:
        src = "theorem div_nz (a b : Nat) (hb : 0 < b) : (a / b) * b = a := by sorry"
        res = gate.scan_lean_source(src)
        self.assertFalse(res["passed"])
        f = res["findings"][0]
        self.assertEqual(f["missing_guard"], "b ∣ a")
        self.assertEqual(f["witness"]["domain_bound"], 3)

    def test_21_c2_one_over_n_ge_2_rejected(self) -> None:
        src = "theorem inv_n (n : Nat) (hn : 2 ≤ n) : 1 / n = 0 := by sorry"
        res = gate.scan_lean_source(src)
        self.assertFalse(res["passed"])
        f = res["findings"][0]
        self.assertEqual(f["rule_id"], "SL-C2-NAT-DIV")
        self.assertEqual(f["witness"]["assignment"], {"n": 2})

    def test_22_c2_full_guard_passes(self) -> None:
        src = "theorem div_ok (a b : Nat) (hb : 0 < b) (hd : b ∣ a) : (a / b) * b = a := by rfl"
        res = gate.scan_lean_source(src)
        self.assertTrue(res["passed"])

    def test_23_c2_mod_zero_and_ne_zero_passes(self) -> None:
        src = "theorem div_ok2 (a b : Nat) (hb : b ≠ 0) (hm : a % b = 0) : (a / b) * b = a := by rfl"
        res = gate.scan_lean_source(src)
        self.assertTrue(res["passed"])


class TestC3EmptyDomain(unittest.TestCase):
    def test_24_c3a_icc_unguarded(self) -> None:
        src = "theorem icc_bad (a b : Nat) : ∀ x ∈ Finset.Icc a b, x = x := by sorry"
        res = gate.scan_lean_source(src)
        self.assertFalse(res["passed"])
        f = res["findings"][0]
        self.assertEqual(f["rule_id"], "SL-C3A-EMPTY-ICC")
        self.assertEqual(f["witness"]["domain_bound"], 2)
        self.assertEqual(f["witness"]["assignment"], {"a": 1, "b": 0})

    def test_25_c3a_icc_guarded(self) -> None:
        src = "theorem icc_ok (a b : Nat) (h : a ≤ b) : ∀ x ∈ Finset.Icc a b, x = x := by sorry"
        res = gate.scan_lean_source(src)
        self.assertTrue(res["passed"])

    def test_26_c3b_ssup_unguarded(self) -> None:
        src = "theorem sup_bad (S : Set Nat) : sSup S ≥ 0 := by sorry"
        res = gate.scan_lean_source(src)
        self.assertFalse(res["passed"])
        self.assertEqual(res["findings"][0]["rule_id"], "SL-C3B-EMPTY-SUP")

    def test_27_c3b_ssup_guarded(self) -> None:
        src = "theorem sup_ok (S : Set Nat) (hS : S.Nonempty) : sSup S ≥ 0 := by sorry"
        res = gate.scan_lean_source(src)
        self.assertTrue(res["passed"])

    def test_28_c3b_finset_max_unguarded(self) -> None:
        src = "theorem max_bad (s : Finset Nat) : Finset.max' s ≥ 0 := by sorry"
        res = gate.scan_lean_source(src)
        self.assertFalse(res["passed"])
        self.assertEqual(res["findings"][0]["rule_id"], "SL-C3B-EMPTY-SUP")


class TestC4SimpleGraph(unittest.TestCase):
    def test_29_c4_graph_no_guards(self) -> None:
        src = "theorem g_bad {V : Type} (G : SimpleGraph V) (u v : V) : G.dist u v ≤ G.diam := by sorry"
        res = gate.scan_lean_source(src)
        self.assertFalse(res["passed"])
        f = res["findings"][0]
        self.assertEqual(f["rule_id"], "SL-C4-GRAPH-VACUITY")
        self.assertIn("G.Connected", f["missing_guard"])
        self.assertIn("Nonempty V", f["missing_guard"])

    def test_30_c4_graph_connected_only_missing_nonempty(self) -> None:
        src = "theorem g_no_ne {V : Type} (G : SimpleGraph V) (hG : G.Connected) (u v : V) : G.dist u v ≤ G.diam := by sorry"
        res = gate.scan_lean_source(src)
        self.assertFalse(res["passed"])
        self.assertEqual(res["findings"][0]["missing_guard"], "Nonempty V")

    def test_31_c4_graph_fully_guarded_passes(self) -> None:
        src = "theorem g_ok {V : Type} (G : SimpleGraph V) (hV : Nonempty V) (hG : G.Connected) (u v : V) : G.dist u v ≤ G.diam := by sorry"
        res = gate.scan_lean_source(src)
        self.assertTrue(res["passed"])


class TestC5QuantifierSwap(unittest.TestCase):
    def test_32_c5_quantifier_swap_unicode(self) -> None:
        src = "theorem bigo_bad (f g : Nat → Nat) : ∀ n, ∃ C, f n ≤ C * g n := by sorry"
        res = gate.scan_lean_source(src)
        self.assertFalse(res["passed"])
        f = res["findings"][0]
        self.assertEqual(f["rule_id"], "SL-C5-QUANTIFIER-SWAP")
        self.assertEqual(f["witness"]["domain_bound"], -1)

    def test_33_c5_quantifier_swap_ascii(self) -> None:
        src = "theorem bigo_bad2 (f g : Nat -> Nat) : forall n, exists C, f n <= C * g n := by sorry"
        res = gate.scan_lean_source(src)
        self.assertFalse(res["passed"])
        self.assertEqual(res["findings"][0]["rule_id"], "SL-C5-QUANTIFIER-SWAP")

    def test_34_c5_uniform_quantifier_passes(self) -> None:
        src = "theorem bigo_ok (f g : Nat → Nat) : ∃ C, ∀ n, f n ≤ C * g n := by sorry"
        res = gate.scan_lean_source(src)
        self.assertTrue(res["passed"])


class TestReportingAndPolicy(unittest.TestCase):
    def test_35_sarif_210_structure(self) -> None:
        src = "theorem sub_bug (a b : Nat) : a - b = 0 := by sorry"
        scan = gate.scan_lean_source(src, filename="sample.lean")
        sarif = gate.to_sarif(scan)
        self.assertEqual(sarif["version"], "2.1.0")
        self.assertEqual(len(sarif["runs"]), 1)
        self.assertEqual(len(sarif["runs"][0]["results"]), 1)
        self.assertEqual(
            sarif["runs"][0]["results"][0]["ruleId"], "SL-C1-NAT-SUB"
        )

    def test_36_jcs_determinism_and_sha256(self) -> None:
        a = {"b": 1, "a": 2}
        b = {"a": 2, "b": 1}
        self.assertEqual(gate.to_jcs_json(a), gate.to_jcs_json(b))
        self.assertEqual(gate.to_jcs_json(a), '{"a":2,"b":1}')
        self.assertEqual(gate.jcs_sha256(a), gate.jcs_sha256(b))
        self.assertEqual(len(gate.jcs_sha256(a)), 64)

    def test_37_zero_ast_assert_in_production_module(self) -> None:
        mod_path = Path(gate.__file__)
        tree = ast.parse(mod_path.read_text(encoding="utf-8"))
        asserts = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
        self.assertEqual(len(asserts), 0)

    def test_38_multiple_declarations_and_line_tracking(self) -> None:
        src = (
            "theorem ok1 (a b : Nat) (h : b ≤ a) : a - b + b = a := by rfl\n"
            "lemma bad2 (x y : Nat) : x - y = 0 := by sorry\n"
            "private theorem bad3 (p q : Nat) : p / q = 0 := by sorry\n"
        )
        res = gate.scan_lean_source(src)
        self.assertEqual(res["declarations_scanned"], 3)
        self.assertEqual(res["findings_count"], 2)
        lines = [f["line"] for f in res["findings"]]
        self.assertEqual(lines, [2, 3])


if __name__ == "__main__":
    unittest.main(verbosity=2)
