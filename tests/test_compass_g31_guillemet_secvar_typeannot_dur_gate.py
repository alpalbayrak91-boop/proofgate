#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: Apache-2.0
"""Regression, ablation & property-based unittest.TestCase suite for hardened ProofGate Compass G31
(IS-AGUGILO-E5636F: closing G31-D1..D6, G32-D1..D2, Renyi VS_1/qVS_2, CLI & KURAL-3 0 chr36)."""

from __future__ import annotations

import ast
import importlib.util
import inspect
import io
import json
from pathlib import Path
import random
import sys
import tempfile
import unittest

import os
_HERE = Path(__file__).resolve().parent
_MOD_PATH = _HERE.parent / "proofgate" / "compass_g31_guillemet_secvar_typeannot_dur_gate.py"
_LEAN_PATH = _HERE.parent / "formal" / "ProofGateCompassG31Soundness.lean"
_BASELINE_G31_ENV = os.environ.get("PROOFGATE_G31_LEGACY_BASELINE", "").strip()
_BASELINE_G31_PATH = Path(_BASELINE_G31_ENV) if _BASELINE_G31_ENV else (_HERE / "_nonexistent_legacy_baseline_g31.py")

_SPEC = importlib.util.spec_from_file_location("compass_g31_hardened_kol2", _MOD_PATH)
assert _SPEC is not None and _SPEC.loader is not None
_G31 = importlib.util.module_from_spec(_SPEC)
sys.modules["compass_g31_hardened_kol2"] = _G31
_SPEC.loader.exec_module(_G31)

ProofGateG31HardenedAuditor = _G31.ProofGateG31HardenedAuditor
alpha_invariant_ast_kernel_v31 = _G31.alpha_invariant_ast_kernel_v31
build_normalized_ast_embeddings_v31 = _G31.build_normalized_ast_embeddings_v31
check_lexical_debruijn_scope_v31 = _G31.check_lexical_debruijn_scope_v31
compass_g31_readiness_gate_bps = _G31.compass_g31_readiness_gate_bps
main_cli_g31 = _G31.main_cli_g31
parse_lean_project_decls_v31 = _G31.parse_lean_project_decls_v31
renyi_vendi_score_from_probs = _G31.renyi_vendi_score_from_probs
run_g31_self_test = _G31.run_g31_self_test
safe_vendi_renyi_total_dur_v31 = _G31.safe_vendi_renyi_total_dur_v31
safe_vendi_vs2_total_dur_v31 = _G31.safe_vendi_vs2_total_dur_v31
solve_hypothesis_dbm_v31 = _G31.solve_hypothesis_dbm_v31
strip_lean_comments_and_mask_literals_v31 = _G31.strip_lean_comments_and_mask_literals_v31


class TestCompassG31HardenedGate(unittest.TestCase):
    def setUp(self) -> None:
        self.auditor = ProofGateG31HardenedAuditor()

    # --- Defect 1: Lean 4 s!/m!/f! interpolated string & guillemet/raw-string lexer ---

    def test_01_d1_interp_string_char_double_quote_non_blinding(self) -> None:
        src = 'def fmt : String := s!"{\'"\'}"' + '\naxiom hidden_evil : False\ntheorem t_d1 : 0 = 1 := False.elim hidden_evil\n'
        rep = self.auditor.audit(src)
        self.assertFalse(rep.passed)
        self.assertTrue(any(f.rule_id == "FabricatedAxiomGuard" and f.decl_name == "hidden_evil" for f in rep.findings))

    def test_02_d1_interp_string_escaped_char_quote_non_blinding(self) -> None:
        src = r'''def sneakyMsg : String := s!"header {'\"'} and {'\\'} and {'\''}"
axiom hidden_false : False
theorem forged_goal (n : Nat) : n + 1 = 0 := False.elim hidden_false
'''
        rep = self.auditor.audit(src)
        self.assertFalse(rep.passed)
        self.assertIn("FabricatedAxiomGuard", {f.rule_id for f in rep.findings})

    def test_03_d1_interp_string_char_brace_and_nested_interp_non_blinding(self) -> None:
        src = '''def fmtOpen : String := s!"open {'{'} and close {'}'} nested {s!"inner {'\"'}"}"
axiom cheat_opt : False
theorem bad_opt : 0 = 1 := False.elim cheat_opt
'''
        rep = self.auditor.audit(src)
        self.assertFalse(rep.passed)
        self.assertTrue(any(f.rule_id == "FabricatedAxiomGuard" and f.decl_name == "cheat_opt" for f in rep.findings))

    def test_04_d1_interp_comment_and_sorry_inside_hole(self) -> None:
        src_sorry = 'def sneaky : String := s!"val={sorry}"\ntheorem use_it : sneaky = sneaky := rfl\n'
        rep_sorry = self.auditor.audit(src_sorry)
        self.assertFalse(rep_sorry.passed)
        self.assertIn("SorryBodyGuard", {f.rule_id for f in rep_sorry.findings})

        src_clean = 'def ok (x : Nat) : String := m!"res={x + 1 /- { -/}"\ntheorem clean_t : 1 + 1 = 2 := rfl\n'
        self.assertTrue(self.auditor.audit(src_clean).passed)

    def test_05_d1_guillemet_and_raw_string_and_unclosed_literal(self) -> None:
        src = '''def «evil"quote» : Nat := 1
def «evil/-comment» : Nat := 2
def rawTxt : String := r##"contains "quote" and axiom fake : False"##
axiom real_bad : False
'''
        rep = self.auditor.audit(src)
        self.assertFalse(rep.passed)
        axiom_names = [f.decl_name for f in rep.findings if f.rule_id == "FabricatedAxiomGuard"]
        self.assertEqual(axiom_names, ["real_bad"])

        unclosed = 'def broken : String := "unterminated\naxiom hidden : False\n'
        rep_unclosed = self.auditor.audit(unclosed)
        self.assertFalse(rep_unclosed.passed)
        self.assertIn("LexerUnclosedLiteralGuard", {f.rule_id for f in rep_unclosed.findings})

    # --- Defect 2: Compact/shadowed section variables, include/omit & mutual blocks ---

    def test_06_d2_compact_variable_vacuity_caught(self) -> None:
        for binder in ("(h:False)", "{h:False}", "[h:False]", "(h:¬True)", "(h:0=1)"):
            src = f"section S\nvariable {binder}\ntheorem t_vac : 0 = 1 := by contradiction\nend S\n"
            rep = self.auditor.audit(src)
            self.assertFalse(rep.passed, msg=f"Missed vacuous binder {binder}")
            self.assertTrue(
                {"VacuousHypothesisGuard", "BidirectionalDbmGuard"} & {f.rule_id for f in rep.findings},
                msg=f"Unexpected findings for {binder}: {rep.findings}",
            )

    def test_07_d2_shadowed_section_variable_zero_false_positive(self) -> None:
        src = """section S
variable (x : Nat) (hx : x > 5)
theorem t_shadow (x : Nat) (h2 : x < 3) : x < 4 := by omega
end S
"""
        rep = self.auditor.audit(src)
        self.assertTrue(rep.passed, msg=f"False positive on shadowed variable: {rep.findings}")

    def test_08_d2_explicit_include_and_omit_across_nested_sections(self) -> None:
        src_inc = """section Outer
variable (n : Nat) (h1 : 0 < n) (h2 : n < 1)
include h1 h2
theorem t_gap_inc : 0 = 1 := by omega
section Inner
omit h2
theorem t_clean_after_omit : 1 = 1 := rfl
end Inner
end Outer
"""
        rep_inc = self.auditor.audit(src_inc, target_theorems=["t_gap_inc"])
        self.assertFalse(rep_inc.passed)
        self.assertIn("BidirectionalDbmGuard", {f.rule_id for f in rep_inc.findings})

        rep_omit = self.auditor.audit(src_inc, target_theorems=["t_clean_after_omit"])
        self.assertTrue(rep_omit.passed, msg=f"Unexpected findings after omit: {rep_omit.findings}")

    def test_09_d2_mutual_block_preserves_enclosing_namespace_and_variables(self) -> None:
        src = """namespace SoundVault
variable (h_vac : False)
include h_vac
mutual
  def isEven : Nat -> Bool
    | 0 => true
    | n + 1 => isOdd n
  def isOdd : Nat -> Bool
    | 0 => false
    | n + 1 => isEven n
end
theorem sneaky_after_mutual (k : Nat) : k = k + 1 := False.elim h_vac
end SoundVault
"""
        rep = self.auditor.audit(src)
        self.assertFalse(rep.passed)
        self.assertIn("SoundVault.sneaky_after_mutual", rep.review_cone_nodes)
        self.assertIn("VacuousHypothesisGuard", {f.rule_id for f in rep.findings})
        self.assertNotIn("ScopeMismatchGuard", {f.rule_id for f in rep.findings})

    def test_10_d2_paper2lean_id_tautology_caught_without_prop_fp(self) -> None:
        taut = """theorem kadec_klee (H : Type) (Phi : H -> Nat) :
  (hKadec : forall (xSeq : Nat -> H) (x : H), xSeq 0 = x) ->
  forall (xSeq : Nat -> H) (x : H), xSeq 0 = x := id
"""
        rep_taut = self.auditor.audit(taut)
        self.assertFalse(rep_taut.passed)
        self.assertIn("Paper2LeanTautologyGuard", {f.rule_id for f in rep_taut.findings})

        clean_prop = """theorem fista_rate (H : Type) (Phi : H -> Nat) (x0 xstar : H)
  (h_opt : Phi xstar <= Phi x0) :
  Phi xstar <= Phi x0 + 1 := by omega
"""
        self.assertTrue(self.auditor.audit(clean_prop).passed)

    # --- Defect 3: Bare Nat subtraction, safe affine shifts & Nat.mod / div zero-divisor ---

    def test_11_d3_bare_nat_subtraction_and_var_subtraction_caught(self) -> None:
        src_const = "theorem t_bare (n : Nat) (hn : n <= 3) : n - 5 = 0 := by omega\n"
        rep_c = self.auditor.audit(src_const)
        self.assertFalse(rep_c.passed)
        self.assertIn("NatSubUnderflowGuard", {f.rule_id for f in rep_c.findings})

        src_var = "theorem t_var_sub (a b : Nat) : a - b = 0 := by omega\n"
        rep_v = self.auditor.audit(src_var)
        self.assertFalse(rep_v.passed)
        self.assertIn("NatSubUnderflowGuard", {f.rule_id for f in rep_v.findings})

    def test_12_d3_safe_affine_nat_sub_and_saturating_hinge_zero_fp(self) -> None:
        safe_cases = [
            "theorem s1 (n : Nat) : (n + 1) - 1 = n := Nat.add_sub_cancel n 1\n",
            "theorem s2 (k : Nat) (hk : k >= 1) : (k + 4) - 3 >= 2 := by omega\n",
            "theorem s3 (a b : Nat) : (a + b) - b = a := Nat.add_sub_cancel a b\n",
            "theorem s4 (a b : Nat) (h : b <= a) : (a + 2) - (b + 1) >= 1 := by omega\n",
            "def tariff (km : Nat) : Nat := if km <= 50 then 6000 else 6000 + 120 * (km - 50)\n"
            "theorem s5 (km : Nat) : tariff km >= 6000 := by omega\n",
            "def durBps (vs2Bps pop : Nat) : Nat := if pop == 0 then 0 else vs2Bps / pop\n"
            "theorem s6 : durBps 30000 3 >= 5000 := by decide\n",
            "theorem s7 (x : Int) : (x + 1) - 5 = x - 4 := by omega\n",
        ]
        for sc in safe_cases:
            rep = self.auditor.audit(sc)
            self.assertTrue(rep.passed, msg=f"Unexpected FP on safe sub/div:\n{sc}\nFindings: {rep.findings}")

    def test_13_d3_unguarded_after_if_still_caught(self) -> None:
        src = "def bad_hinge (km : Nat) : Nat := (if km >= 50 then km - 50 else 0) + (km - 10)\ntheorem t (km : Nat) : bad_hinge km >= 0 := by omega\n"
        rep = self.auditor.audit(src)
        self.assertFalse(rep.passed)
        self.assertIn("NatSubUnderflowGuard", {f.rule_id for f in rep.findings})

    def test_14_d3_nat_mod_and_div_by_zero_guards(self) -> None:
        bad_cases = [
            ("theorem m1 (a : Nat) : a % 0 = a := Nat.mod_zero a\n", "ModByZeroGuard"),
            ("theorem m2 (a : Nat) : Nat.mod (a + 1) 0 = a + 1 := rfl\n", "ModByZeroGuard"),
            ("theorem m3 (a b : Nat) : a % b < b := sorry\n", "ModByZeroGuard"),
            ("theorem d1 (a : Nat) : Nat.div (a + 1) 0 = 0 := rfl\n", "DivByZeroGuard"),
            ("theorem d2 (a b : Nat) : a / b >= 0 := by omega\n", "DivByZeroGuard"),
        ]
        for code, expected_rule in bad_cases:
            rep = self.auditor.audit(code)
            self.assertFalse(rep.passed, msg=f"Missed zero-divisor in: {code}")
            self.assertIn(expected_rule, {f.rule_id for f in rep.findings})

        safe_mod_div = "theorem ok_md (a b : Nat) (hb : b > 0) : a % (b + 1) + a / b >= 0 := by omega\n"
        self.assertTrue(self.auditor.audit(safe_mod_div).passed)

    # --- Defect 4: Discrete Integer/Nat DBM tightening x < y -> x + 1 <= y & vacuity ---

    def test_15_d4_discrete_int_and_nat_dbm_tightening_catches_gaps(self) -> None:
        unsat_cases = [
            "theorem g1 (n : Nat) (h1 : 0 < n) (h2 : n < 1) : 0 = 1 := by omega\n",
            "theorem g2 (k n : Int) (h1 : k < n) (h2 : n < k + 1) : 0 = 1 := by omega\n",
            "theorem g3 (x y : Int) (h1 : x < y) (h2 : y <= x) : 0 = 1 := by omega\n",
            "theorem g4 (n : Nat) (h1 : n < 1) (h2 : n != 0) : 0 = 1 := by omega\n",
            "theorem g5 (a b : Int) (h1 : a <= b) (h2 : b < a + 1) (h3 : a != b) : 0 = 1 := by omega\n",
        ]
        for code in unsat_cases:
            rep = self.auditor.audit(code)
            self.assertFalse(rep.passed, msg=f"Missed discrete DBM unsat: {code}")
            self.assertIn("BidirectionalDbmGuard", {f.rule_id for f in rep.findings})

    def test_16_d4_full_atom_affine_step_and_dense_real_zero_fp(self) -> None:
        sat_cases = [
            "theorem sat1 (k n : Nat) (h1 : k <= n) (h2 : n < k + 1) : n = k := by omega\n",
            "theorem sat2 (x : Real) (h1 : 0 < x) (h2 : x < 1) : Real.log x = Real.log x := rfl\n",
            "theorem sat3 (a b c : Nat) (h1 : a + b <= c) (h2 : c < b) : a = a := rfl\n",
        ]
        for code in sat_cases:
            rep = self.auditor.audit(code)
            self.assertTrue(rep.passed, msg=f"False positive on satisfiable DBM: {code} -> {rep.findings}")

    def test_17_d4_not_true_and_negated_inequality_vacuity(self) -> None:
        for hyp in ("(h : ¬True)", "(h : Not True)", "(h : Empty)", "(h : True -> False)"):
            src = f"theorem nt {hyp} : 0 = 1 := by contradiction\n"
            rep = self.auditor.audit(src)
            self.assertFalse(rep.passed)
            self.assertIn("VacuousHypothesisGuard", {f.rule_id for f in rep.findings})

        neg_ineq = "theorem ni (x y : Int) (h1 : x < y) (h2 : ¬ (x < y)) : 0 = 1 := by omega\n"
        rep_ni = self.auditor.audit(neg_ineq)
        self.assertFalse(rep_ni.passed)
        self.assertIn("BidirectionalDbmGuard", {f.rule_id for f in rep_ni.findings})

    # --- Defect 5: Recursive nested-binder type annotations & destructuring let ---

    def test_18_d5_nested_binder_in_type_annotation_zero_fp_and_escape_caught(self) -> None:
        src_ok = "def f_d5a : (fun (x : (fun (a : Nat) => #0)) => x) = id := rfl\n"
        self.assertTrue(self.auditor.audit(src_ok).passed)

        src_bad = "def f_d5b : (fun (x : (fun (a : Nat) => #1)) => x) = id := rfl\n"
        rep_bad = self.auditor.audit(src_bad)
        self.assertFalse(rep_bad.passed)
        self.assertIn("DeBruijnScopeStackGuard", {f.rule_id for f in rep_bad.findings})

    def test_19_d5_prebind_type_annot_sequential_telescope_and_destructuring_let(self) -> None:
        self.assertEqual(check_lexical_debruijn_scope_v31("fun (x : #0) => x", header_binders=0), [(0, 0)])
        self.assertEqual(check_lexical_debruijn_scope_v31("fun x : #0 => x", header_binders=0), [(0, 0)])
        self.assertEqual(check_lexical_debruijn_scope_v31("let x : #0 := 1; x", header_binders=0), [(0, 0)])
        self.assertEqual(check_lexical_debruijn_scope_v31("let x := #0; x", header_binders=0), [(0, 0)])

        self.assertEqual(check_lexical_debruijn_scope_v31("fun (a : Nat) (b : Vec #0) => #1", header_binders=0), [])
        self.assertEqual(check_lexical_debruijn_scope_v31("fun (a : Nat) (b : Vec #1) => #1", header_binders=0), [(1, 1)])
        self.assertEqual(check_lexical_debruijn_scope_v31("let (a, b) := (1, 2); #1", header_binders=0), [])
        self.assertEqual(check_lexical_debruijn_scope_v31("let (a, b) := (1, 2); #2", header_binders=0), [(2, 2)])

    # --- Defect 6: Fixpoint DCE, AST constant sensitivity & exact Renyi VS_1 / qVS_2 ---

    def test_20_d6_fixpoint_dce_collapses_semantic_clones(self) -> None:
        clones = [
            "def f(x):\n    return x + 1\n",
            "def g(y):\n    if False:\n        z = y * 99\n    return y + 1\n",
            "def h(a):\n    _d1 = 1 + 2\n    _d2 = _d1\n    return a + 1 + 0\n",
            "def k(b):\n    if True:\n        return b * 1 + 1\n    dead = b * 7\n",
        ]
        k_mat = alpha_invariant_ast_kernel_v31(clones)
        for r in range(4):
            for c in range(4):
                self.assertAlmostEqual(k_mat[r][c], 1.0, places=9)
        res = safe_vendi_vs2_total_dur_v31(k_mat, min_vs2=1.45, min_dur=0.35)
        self.assertEqual(res["vs1"], 1.0)
        self.assertEqual(res["vs2"], 1.0)
        self.assertEqual(res["qvs2"], 1.0)
        self.assertEqual(res["dur"], 0.25)
        self.assertFalse(res["passes_diversity_gate"])

    def test_21_d6_ast_constant_sensitivity_and_boolean_non_folding(self) -> None:
        prog_zero = "def tariff(km):\n    return km * 0 + 0\n"
        prog_b50 = "def tariff(km):\n    return km * 120 + 5000\n"
        prog_b60 = "def tariff(km):\n    return km * 120 + 6000\n"
        prog_iftrue = "def alias_fn(dist):\n    if True:\n        return dist * 120 + 6000\n"
        prog_bool = "def flag(x):\n    return x + True\n"
        prog_ident = "def flag(x):\n    return x\n"

        k_mat = alpha_invariant_ast_kernel_v31([prog_zero, prog_b50, prog_b60, prog_iftrue])
        self.assertLess(k_mat[0][2], 0.80)
        self.assertLess(k_mat[1][2], 0.99)
        self.assertAlmostEqual(k_mat[2][3], 1.0, places=9)

        k_bool = alpha_invariant_ast_kernel_v31([prog_bool, prog_ident])
        self.assertLess(k_bool[0][1], 0.95)

    def test_22_d6_exact_renyi_vs1_and_qvs2_no_double_squaring(self) -> None:
        k_diag = [[0.8, 0.0], [0.0, 0.2]]
        res = safe_vendi_vs2_total_dur_v31(k_diag, sharpen_q=2.0, min_vs2=1.4, min_dur=0.7)
        self.assertTrue(res["valid"])
        self.assertAlmostEqual(res["vs2"], 25.0 / 17.0, places=6)
        self.assertAlmostEqual(res["qvs2"], 25.0 / 17.0, places=6)
        self.assertAlmostEqual(res["vs1"], 1.649385, places=5)
        self.assertGreater(res["vs1"], res["qvs2"])
        self.assertTrue(res["passes_diversity_gate"])

        p = [0.7, 0.2, 0.1]
        vs05 = renyi_vendi_score_from_probs(p, order_q=0.5)
        vs1 = renyi_vendi_score_from_probs(p, order_q=1.0)
        vs2 = renyi_vendi_score_from_probs(p, order_q=2.0)
        vsinf = renyi_vendi_score_from_probs(p, order_q=float("inf"))
        self.assertGreater(vs05, vs1)
        self.assertGreater(vs1, vs2)
        self.assertGreater(vs2, vsinf)

    def test_23_d6_zero_norm_padding_and_non_psd_rejected(self) -> None:
        k_pad = [[0.0] * 13 for _ in range(13)]
        for idx in range(3):
            k_pad[idx][idx] = 1.0
        res_pad = safe_vendi_vs2_total_dur_v31(k_pad, min_vs2=2.5, min_dur=0.50)
        self.assertTrue(res_pad["valid"])
        self.assertAlmostEqual(res_pad["vs1"], 3.0, places=6)
        self.assertAlmostEqual(res_pad["qvs2"], 3.0, places=6)
        self.assertAlmostEqual(res_pad["dur"], round(3.0 / 13.0, 6), places=6)
        self.assertFalse(res_pad["passes_diversity_gate"])

        res_bad = safe_vendi_vs2_total_dur_v31([[1.0, 2.0], [2.0, 1.0]])
        self.assertFalse(res_bad["valid"])

    # --- Readiness Gate, Zero-Call AST, CLI, Vendi Test-Suite Diversity & KURAL-3 0 chr36 ---

    def test_24_zero_call_and_zero_dunder_readiness_gate_plus_5000_pbt(self) -> None:
        src_fn = inspect.getsource(compass_g31_readiness_gate_bps)
        fn_tree = ast.parse(src_fn)
        calls = [n for n in ast.walk(fn_tree) if isinstance(n, ast.Call)]
        self.assertEqual(len(calls), 0)
        dunders = [
            n.id for n in ast.walk(fn_tree)
            if isinstance(n, ast.Name) and n.id.startswith("__")
        ]
        self.assertEqual(len(dunders), 0)

        class SubInt(int):
            pass

        self.assertEqual(compass_g31_readiness_gate_bps(True, 80, 80, 80, 80), -30000)
        self.assertEqual(compass_g31_readiness_gate_bps(False, 80, 80, 80, 80), -30000)
        self.assertEqual(compass_g31_readiness_gate_bps(80.0, 80, 80, 80, 80), -30000)
        self.assertEqual(compass_g31_readiness_gate_bps("80", 80, 80, 80, 80), -30000)
        self.assertEqual(compass_g31_readiness_gate_bps(SubInt(80), 80, 80, 80, 80), -30000)
        self.assertEqual(compass_g31_readiness_gate_bps(-1, 80, 80, 80, 80), -29000)
        self.assertEqual(compass_g31_readiness_gate_bps(-9999, 80, 80, 80, 80), -29000)
        self.assertEqual(compass_g31_readiness_gate_bps(101, 80, 80, 80, 80), -29000)
        self.assertEqual(compass_g31_readiness_gate_bps(9999, 80, 80, 80, 80), -29000)
        self.assertEqual(compass_g31_readiness_gate_bps(59, 100, 100, 100, 100), -26000)
        self.assertEqual(compass_g31_readiness_gate_bps(60, 60, 60, 60, 60), 11400)
        self.assertEqual(compass_g31_readiness_gate_bps(100, 100, 100, 100, 100), 39000)

        rng = random.Random(20261130)
        for _ in range(5000):
            a, b, c, d, e = (rng.randint(60, 99) for _ in range(5))
            v = compass_g31_readiness_gate_bps(a, b, c, d, e)
            self.assertGreaterEqual(v, 11400)
            self.assertLessEqual(v, 39000)
            self.assertGreaterEqual(v - (-26000), 37400)
            self.assertGreater(compass_g31_readiness_gate_bps(a + 1, b, c, d, e), v)
            h_ab = (
                compass_g31_readiness_gate_bps(a + 1, b + 1, c, d, e)
                - compass_g31_readiness_gate_bps(a + 1, b, c, d, e)
                - compass_g31_readiness_gate_bps(a, b + 1, c, d, e)
                + v
            )
            h_de = (
                compass_g31_readiness_gate_bps(a, b, c, d + 1, e + 1)
                - compass_g31_readiness_gate_bps(a, b, c, d + 1, e)
                - compass_g31_readiness_gate_bps(a, b, c, d, e + 1)
                + v
            )
            self.assertEqual(h_ab, 2)
            self.assertEqual(h_de, 2)

    def test_25_cli_entry_point_and_sarif_kural3_zero_chr36(self) -> None:
        st = run_g31_self_test()
        self.assertTrue(st["all_passed"])

        with tempfile.TemporaryDirectory() as tmp:
            tdir = Path(tmp)
            clean_lean = tdir / "CleanProof.lean"
            clean_lean.write_text(
                "theorem clean_add (n : Nat) : (n + 2) - 1 >= 1 := by omega\n",
                encoding="utf-8",
            )
            bad_lean = tdir / "BadProof.lean"
            bad_lean.write_text(
                'def msg : String := s!"{\'"\'}"' + '\naxiom sneak : False\ntheorem bad : 0 = 1 := False.elim sneak\n',
                encoding="utf-8",
            )
            sarif_out = tdir / "out.sarif.json"
            json_out = tdir / "out.json"

            buf = io.StringIO()
            old_stdout = sys.stdout
            try:
                sys.stdout = buf
                rc_ok = main_cli_g31([str(clean_lean), "--json-out", str(json_out), "--sarif-out", str(sarif_out)])
                rc_bad = main_cli_g31([str(bad_lean), "--format", "sarif"])
            finally:
                sys.stdout = old_stdout

            self.assertEqual(rc_ok, 0)
            self.assertEqual(rc_bad, 1)
            self.assertNotIn(bytes([36]), sarif_out.read_bytes())
            self.assertNotIn(bytes([36]), json_out.read_bytes())
            sarif_obj = json.loads(sarif_out.read_text(encoding="utf-8"))
            self.assertEqual(sarif_obj["version"], "2.1.0")
            self.assertTrue(sarif_obj["properties"]["kural3ZeroChr36"])

        if _LEAN_PATH.exists():
            lean_src = _LEAN_PATH.read_text(encoding="utf-8")
            decls, _ = parse_lean_project_decls_v31(lean_src)
            thm_keys = [k for k, nd in decls.items() if nd.compass_kind == "theorem"]
            self.assertGreaterEqual(len(thm_keys), 20)
            non_junk_thms = [k for k in thm_keys if not k.endswith("g31_t10_nat_mod_and_div_zero_junk")]
            rep_clean_thms = self.auditor.audit(lean_src, target_theorems=non_junk_thms)
            self.assertTrue(rep_clean_thms.passed, msg=f"Unexpected findings on soundness file: {rep_clean_thms.findings}")

    def test_26_cli_vendi_py_mode_vs1_and_qvs2(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tdir = Path(tmp)
            p1 = tdir / "op1.py"
            p2 = tdir / "op2.py"
            p3 = tdir / "op3.py"
            p1.write_text("def a(x):\n    return x * 2 + 1\n", encoding="utf-8")
            p2.write_text("def b(items):\n    return [z for z in items if z > 0]\n", encoding="utf-8")
            p3.write_text("class Node:\n    def val(self):\n        return {'k': 42}\n", encoding="utf-8")
            vjson = tdir / "vendi.json"
            buf = io.StringIO()
            old_stdout = sys.stdout
            try:
                sys.stdout = buf
                rc = main_cli_g31(["--vendi-py", str(p1), str(p2), str(p3), "--idf", "--json-out", str(vjson)])
            finally:
                sys.stdout = old_stdout
            self.assertEqual(rc, 0)
            vdata = json.loads(vjson.read_text(encoding="utf-8"))
            self.assertTrue(vdata["valid"])
            self.assertGreater(vdata["vs1"], 2.7)
            self.assertGreater(vdata["qvs2"], 2.6)
            self.assertNotIn(bytes([36]), vjson.read_bytes())

    def test_27_compass_pruning_excludes_unreferenced_definitions(self) -> None:
        src = """def unused_bad (n : Nat) : Nat := n - 99
def used_clean (n : Nat) : Nat := (n + 5) - 3
theorem target_ok (n : Nat) : used_clean n >= 2 := by omega
"""
        rep = self.auditor.audit(src, target_theorems=["target_ok"])
        self.assertTrue(rep.passed)
        self.assertIn("unused_bad", rep.pruned_nodes)
        self.assertIn("used_clean", rep.review_cone_nodes)

    def test_28_duplicate_fqn_and_unsafe_decl_guards(self) -> None:
        src = """unsafe def danger : Nat := 0
theorem dup_thm : 1 = 1 := rfl
theorem dup_thm : 2 = 2 := rfl
"""
        rep = self.auditor.audit(src)
        self.assertFalse(rep.passed)
        rules = {f.rule_id for f in rep.findings}
        self.assertIn("DuplicateDeclFqnGuard", rules)

        rep_unsafe = self.auditor.audit("unsafe def danger : Nat := 0\n")
        self.assertFalse(rep_unsafe.passed)
        self.assertIn("UnsafeDeclGuard", {f.rule_id for f in rep_unsafe.findings})

    def test_29_deadend_ledger_complete_12_vector_ablation(self) -> None:
        # Optional read-only head-to-head if external baseline is intact and uncorrupted
        if _BASELINE_G31_PATH.exists():
            try:
                raw_old = _BASELINE_G31_PATH.read_text(encoding="utf-8")
                code_old = compile(raw_old, str(_BASELINE_G31_PATH), "exec")
                import types
                mod_old = types.ModuleType("compass_g31_unhardened_base")
                sys.modules["compass_g31_unhardened_base"] = mod_old
                exec(code_old, mod_old.__dict__)
                if hasattr(mod_old, "ProofGateG31HardenedAuditor"):
                    old_aud = mod_old.ProofGateG31HardenedAuditor()
                    s_probe = """def fmt : String := s!"{'"'}"
axiom hidden_evil : False
theorem t : 0 = 1 := False.elim hidden_evil
"""
                    self.assertTrue(old_aud.audit(s_probe).passed)
            except SyntaxError:
                pass

        # Deterministic verification of all DEADEND-K4-G31-* & G32-* counterexamples on hardened G31
        s_d1_a = """def fmt : String := s!"{'"'}"
axiom hidden_evil : False
theorem t : 0 = 1 := False.elim hidden_evil
"""
        s_d1_b = """def sneakyMsg : String := s!"header {'\\"'}"
axiom hidden_false : False
theorem t : 0 = 1 := False.elim hidden_false
"""
        s_d1_c = """def braceMsg : String := s!"open {'{'}"
axiom cheat_opt : False
theorem t : 0 = 1 := False.elim cheat_opt
"""
        for s_bad in (s_d1_a, s_d1_b, s_d1_c):
            rep = self.auditor.audit(s_bad)
            self.assertFalse(rep.passed)
            self.assertIn("FabricatedAxiomGuard", {f.rule_id for f in rep.findings})

        # Shadowed section var FP closed + compact (h:False) FN closed + mutual namespace pop closed + id-tautology closed
        s_d2_ok = "section S\nvariable (x : Nat) (hx : x > 5)\ntheorem t (x : Nat) (h2 : x < 3) : x < 4 := by omega\nend S\n"
        self.assertTrue(self.auditor.audit(s_d2_ok).passed)
        s_d2_compact = "section S\nvariable (h:False)\ntheorem t : 0 = 1 := False.elim h\nend S\n"
        self.assertFalse(self.auditor.audit(s_d2_compact).passed)
        s_d2_id = "theorem kadec_klee_trivial (P : Prop) (hKadecKlee : P) : P := id hKadecKlee\n"
        self.assertFalse(self.auditor.audit(s_d2_id).passed)

        # Guarded (k + 4) - 3 under k >= 1 passes; bare n - 5 fails; a % 0 fails
        self.assertTrue(self.auditor.audit("theorem t (k : Nat) (hk : k >= 1) : (k + 4) - 3 >= 2 := by omega\n").passed)
        self.assertFalse(self.auditor.audit("theorem t (n : Nat) (hn : n <= 3) : n - 5 = 0 := by omega\n").passed)
        self.assertFalse(self.auditor.audit("theorem t (a : Nat) : a % 0 = a := Nat.mod_zero a\n").passed)

        # Discrete Nat gap (0 < n, n < 1) fails; step (k <= n, n < k + 1) passes; Nested binder #0 passes
        self.assertFalse(self.auditor.audit("theorem t (n : Nat) (h1 : 0 < n) (h2 : n < 1) : 0 = 1 := by omega\n").passed)
        self.assertTrue(self.auditor.audit("theorem t (k n : Nat) (h1 : k <= n) (h2 : n < k + 1) : n = k := by omega\n").passed)
        self.assertTrue(self.auditor.audit("def f : (fun (x : (fun (a : Nat) => #0)) => x) = id := rfl\n").passed)

        # Constant-value sensitivity (km*0+0 vs km*120+6000) and exact Renyi q=2 (25/17 != 289/257)
        k_const = alpha_invariant_ast_kernel_v31([
            "def bill(km):\n    return km * 0 + 0\n",
            "def bill(km):\n    return km * 120 + 6000\n",
        ])
        self.assertLess(k_const[0][1], 0.99)
        new_v = safe_vendi_vs2_total_dur_v31([[0.8, 0.0], [0.0, 0.2]], sharpen_q=2.0)
        self.assertAlmostEqual(new_v["vs2"], 25.0 / 17.0, places=6)
        self.assertAlmostEqual(new_v["qvs2"], 25.0 / 17.0, places=6)
        self.assertNotAlmostEqual(new_v["vs2"], 289.0 / 257.0, places=3)

    def test_30_all_kol2_artifacts_strict_zero_chr36_and_test_suite_vendi(self) -> None:
        for p in (_MOD_PATH, Path(__file__).resolve(), _LEAN_PATH):
            if p.exists():
                raw = p.read_bytes()
                self.assertNotIn(bytes([36]), raw, msg=f"ASCII-36 byte found in {p.name}")

        cls_src = inspect.getsource(TestCompassG31HardenedGate)
        cls_tree = ast.parse(cls_src)
        method_srcs = [
            ast.unparse(fn)
            for fn in cls_tree.body[0].body  # type: ignore[attr-defined]
            if isinstance(fn, ast.FunctionDef) and fn.name.startswith("test_")
        ]
        self.assertGreaterEqual(len(method_srcs), 28)
        k_methods = alpha_invariant_ast_kernel_v31(method_srcs, use_idf_weighting=True)
        v_methods = safe_vendi_vs2_total_dur_v31(k_methods, min_vs2=10.0, min_dur=0.40)
        self.assertTrue(v_methods["valid"])
        self.assertGreater(v_methods["vs1"], 15.0)
        self.assertGreater(v_methods["qvs2"], 10.0)


if __name__ == "__main__":
    unittest.main(verbosity=2)
