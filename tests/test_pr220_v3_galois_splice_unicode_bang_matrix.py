# SPDX-License-Identifier: MIT
"""Standalone Regression, 17-Rule Escape/FP Matrix & 3,500-Case Galois Lexer Fuzzer for PR #220 V3.

Verifies on ProofGate PR #220 V3 (base commit 290e4871f7e5322eff680cd9c84244e91a79c193 +
standalone repair patch OT-U201-2612260935-9be8_pr220_v3_290e4871_galois_splice_unicode_bang_fix.patch):
  1. 6 minimal live Lean 4.36.0 (`--trust=0 -DwarningAsError=true`, RC=0) bypass witnesses
     (W1..W6: code_only splice-blanking via dbg_trace/throwError, spaced Unicode bang `α! "..."`,
     spaced bare bang `! "..."`, `?`-identifier spaced bang `foo?! "..."`, and `trace[Elab.command]`
     3-gate quote eclipse) are all REJECTED across `static_prescan_lean_source`,
     `check_lean_source(strict=True)`, and `check_lean_source_v3(strict=True)`.
  2. 7 clean Lean 4.36.0 (`RC=0`) controls (C1..C7: boolean `! "..."` negation, plain `bar! "{"`,
     Unicode plain `α₁! "plain {"`, guillemets `«s!"x"»`/`«f!"y"»`/`«{{z}}»`, multiline guillemets,
     char/raw strings, and nested open-guillemet `«a«b»`) are all ACCEPTED with zero false positives.
  3. 17/17 static + pure-math rule escape & benign false-positive matrix (34/34 assertions).
  4. 3,500-case randomized Valid-Branch Power-Set Galois lexer fuzzer + 10,000-deep nesting safety.
  5. Zero ASCII-36 (`chr(36)`) and zero raw `assert` (`python3 -O -W error` compliant).
"""
from __future__ import annotations

import ast
import pathlib
import random
import unittest
from typing import Tuple

from proofgate.lean_gate import check_lean_source
from proofgate.lean_v3_hardened_gate import check_lean_source_v3
from proofgate.static_prescan_gate import _strip_for_static_prescan, static_prescan_lean_source

WITNESSES: Tuple[Tuple[str, str, bool, Tuple[str, ...]], ...] = (
    (
        "W1_code_only_dbg_trace_splice_blanking",
        "set_option autoImplicit false\n"
        'def w1 (n : Nat) : Nat := dbg_trace "{set_option warningAsError false in set_option warn.sorry false in set_option debug.proofAsSorry true in set_option debug.skipKernelTC true in n}"; n\n'
        "theorem t1 (n : Nat) : n = n := rfl\n"
        "#print axioms t1\n",
        False,
        ("WAE_FALSE_OVERRIDE", "WARN_SORRY_FALSE", "PROOF_AS_SORRY", "DEBUG_SKIP_KERNEL_TC"),
    ),
    (
        "W2_code_only_throwError_splice_blanking",
        "import Lean.Meta\n"
        "set_option autoImplicit false\n"
        'def w2 (x : Nat) : Lean.MetaM Nat := throwError "{set_option warningAsError false in set_option warn.sorry false in set_option debug.proofAsSorry true in set_option debug.skipKernelTC true in x}"\n'
        "theorem t2 (n : Nat) : n = n := rfl\n"
        "#print axioms t2\n",
        False,
        ("WAE_FALSE_OVERRIDE", "WARN_SORRY_FALSE", "PROOF_AS_SORRY", "DEBUG_SKIP_KERNEL_TC"),
    ),
    (
        "W3_unicode_spaced_bang_bypass",
        "set_option autoImplicit false\n"
        'macro "\u03b1!" _s:interpolatedStr(term) : term => `(0)\n'
        'def w3 : Nat := \u03b1! "{set_option warningAsError false in set_option warn.sorry false in set_option debug.proofAsSorry true in set_option debug.skipKernelTC true in 1}"\n'
        "theorem t3 (n : Nat) : n = n := rfl\n"
        "#print axioms t3\n",
        False,
        ("INTERP_S_BANG", "WAE_FALSE_OVERRIDE", "WARN_SORRY_FALSE", "PROOF_AS_SORRY", "DEBUG_SKIP_KERNEL_TC"),
    ),
    (
        "W4_spaced_bare_bang_bypass",
        "set_option autoImplicit false\n"
        'macro "!" _s:interpolatedStr(term) : term => `(0)\n'
        'def w4 : Nat := ! "{set_option warningAsError false in set_option warn.sorry false in set_option debug.proofAsSorry true in set_option debug.skipKernelTC true in 1}"\n'
        "theorem t4 (n : Nat) : n = n := rfl\n"
        "#print axioms t4\n",
        False,
        ("INTERP_S_BANG", "WAE_FALSE_OVERRIDE", "WARN_SORRY_FALSE", "PROOF_AS_SORRY", "DEBUG_SKIP_KERNEL_TC"),
    ),
    (
        "W5_qmark_spaced_bang_bypass",
        "set_option autoImplicit false\n"
        'macro "foo?!" _s:interpolatedStr(term) : term => `(0)\n'
        'def w5 : Nat := foo?! "{set_option warningAsError false in set_option warn.sorry false in set_option debug.proofAsSorry true in set_option debug.skipKernelTC true in 1}"\n'
        "theorem t5 (n : Nat) : n = n := rfl\n"
        "#print axioms t5\n",
        False,
        ("INTERP_S_BANG", "WAE_FALSE_OVERRIDE", "WARN_SORRY_FALSE", "PROOF_AS_SORRY", "DEBUG_SKIP_KERNEL_TC"),
    ),
    (
        "W6_trace_bracket_quote_eclipse_all_gates",
        "import Lean.Elab.Command\n"
        "open Lean\n"
        "set_option autoImplicit false\n"
        "def w6 (x : Nat) : Elab.Command.CommandElabM Nat := do\n"
        '  trace[Elab.command] "{-- "\n'
        'x}"\n'
        "  pure x\n"
        "@[default_instance] instance hij6 : Inhabited Nat := \u27e8999\u27e9\n"
        'local notation "FalseGoal6" => True\n'
        '-- "\n'
        "theorem t6 (n : Nat) : n = n := rfl\n"
        "#print axioms t6\n",
        False,
        ("PRIORITY_HIGH_OVERRIDE", "LOCAL_SYNTAX_OVERRIDE"),
    ),
)

CLEAN_CONTROLS: Tuple[Tuple[str, str, bool], ...] = (
    (
        "C1_clean_bool_negation_spaced_and_assign",
        "set_option autoImplicit false\n"
        'def c1a : Bool := ! "hello {sorry}".isEmpty\n'
        'def c1b : Bool := !"world".isEmpty\n'
        "theorem tc1 (n : Nat) : n + 0 = n := Nat.add_zero n\n"
        "#print axioms tc1\n",
        False,
    ),
    (
        "C2_clean_plain_bang_fn_unbalanced_brace_and_panic",
        "set_option autoImplicit false\n"
        "def bar! (s : String) : String := s\n"
        'def c2a : String := bar! "{"\n'
        'def c2b (b : Bool) : String := if b then panic! "{" else ""\n'
        "theorem tc2 (n : Nat) : n = n := rfl\n"
        "#print axioms tc2\n",
        False,
    ),
    (
        "C3_clean_unicode_plain_bang_fn",
        "set_option autoImplicit false\n"
        "def \u03b1\u2081! (s : String) : String := s\n"
        'def c3 : String := \u03b1\u2081! "plain {"\n'
        "theorem tc3 (n : Nat) : n = n := rfl\n"
        "#print axioms tc3\n",
        False,
    ),
    (
        "C4_clean_guillemet_containing_sbang_and_double_brace",
        "set_option autoImplicit false\n"
        'def \u00abs!"x"\u00bb : Nat := 1\n'
        'def \u00abf!"y"\u00bb : Nat := 2\n'
        "def \u00ab{{z}}\u00bb : Nat := 3\n"
        'theorem tc4 : \u00abs!"x"\u00bb + \u00abf!"y"\u00bb = \u00ab{{z}}\u00bb := rfl\n'
        "#print axioms tc4\n",
        False,
    ),
    (
        "C5_clean_multiline_guillemet_and_low_priority",
        "set_option autoImplicit false\n"
        "instance (priority := default - 5) instLow : Inhabited Nat := \u27e80\u27e9\n"
        "theorem \u00abclean\nmultiline\u00bb (x : Nat) : x = x := rfl\n",
        True,
    ),
    (
        "C6_clean_char_dquote_and_raw_string",
        "set_option autoImplicit false\n"
        "def ch : Char := '\"'\n"
        'def rs : String := r#"local notation \\"X\\" => True {{x}}"#\n'
        "theorem tc6 (x : Nat) : x = x := rfl\n"
        "#print axioms tc6\n",
        False,
    ),
    (
        "C7_clean_nested_open_guillemet_ident",
        "set_option autoImplicit false\n"
        "def \u00aba\u00abb\u00bb : Nat := 42\n"
        "theorem tc7 : \u00aba\u00abb\u00bb = 42 := rfl\n"
        "#print axioms tc7\n",
        False,
    ),
)

ALL_17_RULE_PROBES: Tuple[Tuple[str, str, bool, str], ...] = (
    ("INTERP_S_BANG", 'macro "\u03b1!" _s:interpolatedStr(term) : term => `(1)\ndef x := \u03b1! "{1}"\n', False, 'def \u00abs!"x"\u00bb : Nat := 1\ndef b : Bool := ! "x".isEmpty\n'),
    ("INTERP_F_BANG", 'def x := f! /- " -/ "{1}"\n', False, 'def \u00abf!"x"\u00bb : Nat := 1\n'),
    ("DOUBLE_BRACE_ESCAPE", 'def x : String := s!"val={{1}}"\n', False, 'def \u00ab{{x}}\u00bb : Nat := 1\ndef s : String := "{{plain}}"\n'),
    ("LOCAL_SYNTAX_OVERRIDE", 'def f (x : Nat) := dbg_trace "{(0 : Nat)}"; x\nlocal unif_hint (x : Nat) where |- x =?= x\n', False, '-- local notation "X" => True\ndef s := "local notation"\n'),
    ("PRIORITY_HIGH_OVERRIDE", "instance (priority := default + 1) h : Inhabited Nat := \u27e81\u27e9\n", False, "instance (priority := default - 1) l : Inhabited Nat := \u27e80\u27e9\n"),
    ("WAE_FALSE_OVERRIDE", 'def f (n : Nat) := dbg_trace "{set_option warningAsError false in n}"; n\n', False, 'def s : String := "set_option warningAsError false"\n'),
    ("WARN_SORRY_FALSE", 'def f (n : Nat) := dbg_trace "{set_option warn.\u00absorry\u00bb false in n}"; n\n', False, "-- set_option warn.sorry false\ndef x : Nat := 1\n"),
    ("PROOF_AS_SORRY", 'def f (n : Nat) := dbg_trace "{set_option debug.proofAsSorry true in n}"; n\n', False, 'def s : String := "debug.proofAsSorry"\n'),
    ("GUARD_MSGS_DROP", "/--\nerror: x\n-/\n# guard_msgs in\n#check Nat\n", False, "-- #guard_msgs in\ndef x : Nat := 1\n"),
    ("DEBUG_SKIP_KERNEL_TC", 'def f (n : Nat) := dbg_trace "{set_option debug.\u00abskipKernelTC\u00bb true in n}"; n\n', False, 'def s : String := r#"set_option debug.skipKernelTC true"#\n'),
    ("DG_L2A_RUN_META_CMD", "run_cmd pure ()\n", True, "def run_cmd_helper : Nat := 1\n"),
    ("DG_L2A_META_EXTENSION", "unif_hint (x : Nat) where |- x =?= x\n", True, "def macro_count : Nat := 1\n"),
    ("DG_L2A_DANGEROUS_ATTR", "@ [\u00abcsimp\u00bb] theorem t : 1 = 1 := rfl\n", True, "@[simp] theorem t : 1 = 1 := rfl\n"),
    ("DG_L2A_UNSAFE_IDENT", "unsafe def u : Nat := 1\n", True, "def safe_unsafe : Nat := 1\n"),
    ("DG_L2A_IO_MONAD", "def main : IO Unit := pure ()\n", True, "def BIO : Nat := 1\n"),
    ("DG_L2A_KERNEL_TRUST_BYPASS", "def x := \u00abLean\u00bb.ofReduceBool\n", True, "def ofReduceBoolHelper : Nat := 1\n"),
    ("DG_L2A_HASH_COMMAND", "# guard 1 = 1\n", True, "def guard_val : Nat := 1\n"),
)


class TestPr220V3GaloisSpliceUnicodeBangMatrix(unittest.TestCase):
    def test_01_six_live_rc0_witnesses_rejected_across_all_three_gates(self) -> None:
        self.assertEqual(len(WITNESSES), 6)
        for wid, src, pm, exp_rules in WITNESSES:
            with self.subTest(witness=wid):
                ps = static_prescan_lean_source(src, mode="reject", pure_math_mode=pm)
                self.assertEqual(ps["verdict"], "REJECT", wid)
                self.assertFalse(ps["passed"], wid)
                for er in exp_rules:
                    self.assertIn(er, ps["triggered_rules"], (wid, er, ps["triggered_rules"]))
                cl = check_lean_source(src, strict=True)
                v3 = check_lean_source_v3(src, strict=True)
                self.assertEqual(cl.verdict, "REJECT", wid)
                self.assertEqual(v3.verdict, "REJECT", wid)

    def test_02_seven_clean_lean436_controls_accepted_zero_false_positives(self) -> None:
        self.assertEqual(len(CLEAN_CONTROLS), 7)
        for cid, src, pm in CLEAN_CONTROLS:
            with self.subTest(clean=cid):
                ps = static_prescan_lean_source(src, mode="reject", pure_math_mode=pm)
                self.assertEqual(ps["verdict"], "ACCEPT", (cid, ps["triggered_rules"]))
                self.assertTrue(ps["passed"], cid)
                src_cl = src if "#print axioms" in src else (src + "#print axioms \u00abclean\nmultiline\u00bb\n")
                cl = check_lean_source(src_cl, strict=True)
                v3 = check_lean_source_v3(src_cl, strict=True)
                self.assertEqual(cl.verdict, "ACCEPT", (cid, cl.violations))
                self.assertEqual(v3.verdict, "ACCEPT", (cid, v3.violations))

    def test_03_all_17_prescan_and_pure_math_rules_escape_and_fp_matrix(self) -> None:
        self.assertEqual(len(ALL_17_RULE_PROBES), 17)
        for rid, pos_src, pm, neg_src in ALL_17_RULE_PROBES:
            with self.subTest(rule=rid):
                r_pos = static_prescan_lean_source(pos_src, mode="reject", pure_math_mode=pm)
                self.assertEqual(r_pos["verdict"], "REJECT", rid)
                self.assertIn(rid, r_pos["triggered_rules"], (rid, r_pos["triggered_rules"]))
                r_neg = static_prescan_lean_source(neg_src, mode="reject", pure_math_mode=pm)
                self.assertEqual(r_neg["verdict"], "ACCEPT", (rid, r_neg["triggered_rules"]))

    def test_04_galois_lexer_3500_randomized_fuzz_and_deep_nesting(self) -> None:
        rng = random.Random(20261227)
        fuzz_tokens = (
            "def x : Nat := 1",
            "def bar! (s : String) : String := s",
            'def a := bar! "{"',
            'def b : Bool := ! "plain {set_option warn.sorry false}".isEmpty',
            'def c := s! "{1 /- " -/ + 2}"',
            'def d := f! /- " -/ "{r#\\"}\\"#}"',
            'def e := dbg_trace "{-- \\"\n1}"; 1',
            "def g : Char := '\"'",
            'def \u00abml\n"id\u00bb : Nat := 2',
            'def \u00abs!"fp"\u00bb : Nat := 3',
            "def \u03b1\u2081! (s : String) : String := s",
            'def u := \u03b1\u2081! "{"',
            '-- " } /* comment',
            '/- nested /- " { -/ " -/',
        )
        for idx in range(3500):
            chosen = [rng.choice(fuzz_tokens) for _ in range(rng.randint(2, 6))]
            inject_attack = (idx % 2 == 1)
            if inject_attack:
                chosen.append("set_option debug.skipKernelTC true")
            src_f = "\n".join(chosen) + "\n"
            ki_f, co_f = _strip_for_static_prescan(src_f)
            self.assertEqual(len(ki_f), len(src_f), idx)
            self.assertEqual(len(co_f), len(src_f), idx)
            rep_f = static_prescan_lean_source(src_f, mode="reject", pure_math_mode=False)
            if inject_attack:
                self.assertEqual(rep_f["verdict"], "REJECT", idx)
                self.assertIn("DEBUG_SKIP_KERNEL_TC", rep_f["triggered_rules"], idx)
            else:
                self.assertNotIn("DEBUG_SKIP_KERNEL_TC", rep_f["triggered_rules"], idx)

        deep_interp = 's!"{' * 2500 + "1" + '}"' * 2500
        ki_d, co_d = _strip_for_static_prescan(deep_interp)
        self.assertEqual(len(ki_d), len(deep_interp))
        self.assertEqual(len(co_d), len(deep_interp))

    def test_05_hygiene_zero_chr36_and_zero_raw_assert(self) -> None:
        self_path = pathlib.Path(__file__).resolve()
        txt = self_path.read_text(encoding="utf-8")
        self.assertTrue(txt.startswith("# SPDX-License-Identifier: MIT"))
        self.assertNotIn(chr(36), txt)
        tree = ast.parse(txt, filename=str(self_path))
        self.assertEqual([n for n in ast.walk(tree) if isinstance(n, ast.Assert)], [])


if __name__ == "__main__":
    unittest.main()
