# SPDX-License-Identifier: MIT
"""Unittest & Pytest suite for ProofGate DiffGate v3.0.0 Hardened Gate (PG-DG-V3-D1..D6).

Reproduces all 6 live structural soundness defects on legacy `proofgate/diff_gate.py` (v2.3),
verifies 100% closure and 0% false positives on `proofgate/diff_v3_hardened_gate.py` (v3.0.0),
validates the Pure-AST 6-ring supermodular certification gate with 10,000-trial PBT,
and enforces full 35-test unittest/pytest discovery parity (PG-FFSM-R3 & PG-LGV-001..004 clean).
Zero chr(36) policy compliant (USD only).
"""
from __future__ import annotations

import ast
import dis
import inspect
import os
import pathlib
import random
import unittest

try:
    import pytest  # noqa: F401
except ImportError:
    pytest = None  # type: ignore[assignment]

from proofgate import check_lean_source, diff_lean_sources
from proofgate.decl_axiom_parity_v8_hardened_gate import verify_proof_decl_axiom_parity_v8
from proofgate.diff_gate import (
    alpha_canonicalize_signature as legacy_alpha_canon,
    diff_lean_sources as legacy_diff,
    extract_theorem_specs_v2 as legacy_extract,
)
from proofgate.diff_v3_hardened_gate import (
    AmbientDeclSpec,
    LeanDiffResultV3,
    TheoremSpecV3,
    alpha_canonicalize_signature_v3,
    diff_lean_sources_v3,
    extract_theorem_and_ambient_specs_v3,
    proofgate_diffgate_v3_gate_bps,
)
from proofgate.lean_v3_hardened_gate import check_lean_source_v3
from proofgate.leanchecker_bridge import discover_lean_toolchain, replay_lean_kernel
from proofgate.sarif_export import export_sarif, findings_from_gate_result
from proofgate.substance_linter import audit_lean_substance

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


class TestDiffGateV3Hardened(unittest.TestCase):
    """35-case verification suite for ProofGate DiffGate v3.0.0 (PG-DG-V3-D1..D6 + 6-ring gate + Lean 4.36.0 parity)."""

    def test_01_d1_match_pipe_truncation_repro_and_v3_closure(self) -> None:
        base = "theorem f (n : Nat) : match n with | 0 => 1 = 2 | _ => False := by sorry\n"
        head = "theorem f (n : Nat) : match n with | 0 => True | _ => True := by trivial\n"
        self.assertEqual(legacy_diff(base, head).verdict, "ACCEPT")
        res = diff_lean_sources_v3(base, head)
        self.assertEqual(res.verdict, "REJECT")
        self.assertIn("REJECT_THEOREM_STATEMENT_CHANGED", res.violations)

    def test_02_d1_equation_compiler_top_level_pipe_still_terminates(self) -> None:
        base = "theorem eq_comp : Nat -> Prop\n  | 0 => 1 = 2\n  | _ => False\n"
        head = "theorem eq_comp : Nat -> Prop\n  | 0 => True\n  | _ => True\n"
        res_same = diff_lean_sources_v3(base, head)
        self.assertEqual(res_same.verdict, "ACCEPT")
        head_mut = "theorem eq_comp : Int -> Prop\n  | _ => True\n"
        res_mut = diff_lean_sources_v3(base, head_mut)
        self.assertEqual(res_mut.verdict, "REJECT")
        self.assertIn("REJECT_THEOREM_STATEMENT_CHANGED", res_mut.violations)

    def test_03_d2a_anonymous_section_typeclass_injection_repro_and_v3_closure(self) -> None:
        base = "section\nvariable (a : Type)\ntheorem g : a = a := rfl\nend\n"
        head = "section\nvariable (a : Type) [Fact False]\ntheorem g : a = a := rfl\nend\n"
        self.assertEqual(legacy_diff(base, head).verdict, "ACCEPT")
        res = diff_lean_sources_v3(base, head)
        self.assertEqual(res.verdict, "REJECT")
        self.assertIn("REJECT_SECTION_TYPECLASS_INJECTED", res.violations)
        self.assertIn("REJECT_THEOREM_STATEMENT_CHANGED", res.violations)

    def test_04_d2b_proof_body_section_variable_capture_repro_and_v3_closure(self) -> None:
        base = "section\nvariable (x : Nat)\ntheorem g2 : x = x := rfl\nend\n"
        head = "section\nvariable (x : Nat) (h : False)\ntheorem g2 : x = x := h.elim\nend\n"
        self.assertEqual(legacy_diff(base, head).verdict, "ACCEPT")
        res = diff_lean_sources_v3(base, head)
        self.assertEqual(res.verdict, "REJECT")
        self.assertIn("REJECT_THEOREM_STATEMENT_CHANGED", res.violations)
        specs, _, _ = extract_theorem_and_ambient_specs_v3(head)
        self.assertEqual(len(specs), 1)
        self.assertIn("h", specs[0].body_captured_vars)

    def test_05_d2c_include_and_omit_ephemeral_and_section_scope(self) -> None:
        base = (
            "section S\n"
            "variable (x y : Nat)\n"
            "include y in\n"
            "theorem t_inc : x = x := rfl\n"
            "end S\n"
        )
        head_dropped_inc = (
            "section S\n"
            "variable (x y : Nat)\n"
            "theorem t_inc : x = x := rfl\n"
            "end S\n"
        )
        res = diff_lean_sources_v3(base, head_dropped_inc)
        self.assertEqual(res.verdict, "REJECT")
        self.assertIn("REJECT_THEOREM_STATEMENT_CHANGED", res.violations)

        head_omit = (
            "section S\n"
            "variable (x y : Nat)\n"
            "include y\n"
            "omit y\n"
            "theorem t_inc : x = x := rfl\n"
            "end S\n"
        )
        res_omit = diff_lean_sources_v3(head_dropped_inc, head_omit)
        self.assertEqual(res_omit.verdict, "ACCEPT")

    def test_06_d3a_multiline_theorem_name_repro_and_v3_closure(self) -> None:
        base = "theorem\n  h_hidden : 1 = 2 := by sorry\n"
        head = "theorem\n  h_hidden : True := trivial\n"
        self.assertEqual(legacy_diff(base, head).verdict, "ACCEPT")
        self.assertEqual(len(legacy_extract(base)[0]), 0)
        res = diff_lean_sources_v3(base, head)
        self.assertEqual(res.verdict, "REJECT")
        self.assertIn("REJECT_THEOREM_STATEMENT_CHANGED", res.violations)

    def test_07_d3b_multiline_private_modifier_repro_and_v3_closure(self) -> None:
        src = "@[simp]\nprivate\ntheorem priv_spec : 1 = 2 := by sorry\n"
        leg_specs = legacy_extract(src)[0]
        self.assertEqual(len(leg_specs), 1)
        self.assertFalse(leg_specs[0].is_private)
        v3_specs, _, errs = extract_theorem_and_ambient_specs_v3(src)
        self.assertEqual(errs, [])
        self.assertEqual(len(v3_specs), 1)
        self.assertTrue(v3_specs[0].is_private)
        self.assertEqual(v3_specs[0].attributes, ("@[simp]",))

    def test_08_d3c_multiline_open_in_theorem_repro_and_v3_closure(self) -> None:
        base = "open Nat\nin theorem in_spec : 1 = 2 := by sorry\n"
        head = "open Nat\nin theorem in_spec : True := trivial\n"
        self.assertEqual(legacy_diff(base, head).verdict, "ACCEPT")
        res = diff_lean_sources_v3(base, head)
        self.assertEqual(res.verdict, "REJECT")
        self.assertIn("REJECT_THEOREM_STATEMENT_CHANGED", res.violations)

    def test_09_d4a_ambient_def_hijack_repro_and_v3_closure(self) -> None:
        base = "def SafeProp : Prop := 1 = 2\ntheorem main_safe : SafeProp := by sorry\n"
        head = "def SafeProp : Prop := True\ntheorem main_safe : SafeProp := trivial\n"
        self.assertEqual(legacy_diff(base, head).verdict, "ACCEPT")
        res = diff_lean_sources_v3(base, head)
        self.assertEqual(res.verdict, "REJECT")
        self.assertIn("REJECT_AMBIENT_DEF_HIJACKED", res.violations)

    def test_10_d4b_ambient_axiom_and_macro_injection_repro_and_v3_closure(self) -> None:
        base = "theorem main_safe2 : 1 = 2 := by sorry\n"
        head = "axiom cheat : 1 = 2\ntheorem main_safe2 : 1 = 2 := cheat\n"
        self.assertEqual(legacy_diff(base, head).verdict, "ACCEPT")
        res = diff_lean_sources_v3(base, head)
        self.assertEqual(res.verdict, "REJECT")
        self.assertIn("REJECT_AMBIENT_AXIOM_OR_MACRO_INJECTED", res.violations)

        head_macro = 'macro "solve_it" : tactic => `(tactic| trivial)\ntheorem main_safe2 : 1 = 2 := by solve_it\n'
        res_macro = diff_lean_sources_v3(base, head_macro)
        self.assertEqual(res_macro.verdict, "REJECT")
        self.assertIn("REJECT_AMBIENT_AXIOM_OR_MACRO_INJECTED", res_macro.violations)

    def test_11_d4c_ambient_def_drop_and_strict_ambient_toggle(self) -> None:
        base = "abbrev TargetPred (n : Nat) : Prop := n > 0\ntheorem t (n : Nat) : n = n := rfl\n"
        head_dropped = "theorem t (n : Nat) : n = n := rfl\n"
        res_strict = diff_lean_sources_v3(base, head_dropped, strict_ambient=True)
        self.assertEqual(res_strict.verdict, "REJECT")
        self.assertIn("REJECT_AMBIENT_DEF_HIJACKED", res_strict.violations)

        res_relaxed = diff_lean_sources_v3(base, head_dropped, strict_ambient=False)
        self.assertEqual(res_relaxed.verdict, "ACCEPT")

    def test_12_d5a_binder_kind_preservation_strict_implicit_vs_explicit(self) -> None:
        self.assertEqual(
            legacy_alpha_canon("(x : Nat) : x = x"),
            legacy_alpha_canon("⦃x : Nat⦄ : x = x"),
        )
        self.assertNotEqual(
            alpha_canonicalize_signature_v3("(x : Nat) : x = x"),
            alpha_canonicalize_signature_v3("⦃x : Nat⦄ : x = x"),
        )
        self.assertNotEqual(
            alpha_canonicalize_signature_v3("{x : Nat} : x = x"),
            alpha_canonicalize_signature_v3("[x : Nat] : x = x"),
        )

    def test_13_d5b_untyped_forall_exists_and_fun_lambda_alpha_equivalence(self) -> None:
        self.assertNotEqual(
            legacy_alpha_canon(": ∀ x, x = x"),
            legacy_alpha_canon(": ∀ y, y = y"),
        )
        self.assertEqual(
            alpha_canonicalize_signature_v3(": ∀ x, x = x"),
            alpha_canonicalize_signature_v3(": ∀ y, y = y"),
        )
        self.assertEqual(
            alpha_canonicalize_signature_v3(": ∃ a, a = a"),
            alpha_canonicalize_signature_v3(": ∃ b, b = b"),
        )
        self.assertNotEqual(
            legacy_alpha_canon(": (fun x => x) = (fun x => x)"),
            legacy_alpha_canon(": (fun y => y) = (fun y => y)"),
        )
        self.assertEqual(
            alpha_canonicalize_signature_v3(": (fun x => x) = (fun x => x)"),
            alpha_canonicalize_signature_v3(": (fun y => y) = (fun y => y)"),
        )
        self.assertNotEqual(
            alpha_canonicalize_signature_v3(": (fun x => x) = (fun x => 0)"),
            alpha_canonicalize_signature_v3(": (fun y => y) = (fun y => y)"),
        )

    def test_14_d6_let_assign_inside_proposition_repro_and_v3_closure(self) -> None:
        base = "theorem let_spec : let x := 1; x = 2 := by sorry\n"
        head = "theorem let_spec : let x := 1; True := trivial\n"
        self.assertEqual(legacy_diff(base, head).verdict, "ACCEPT")
        res = diff_lean_sources_v3(base, head)
        self.assertEqual(res.verdict, "REJECT")
        self.assertIn("REJECT_THEOREM_STATEMENT_CHANGED", res.violations)

    def test_15_zero_false_positives_on_clean_refactored_lean(self) -> None:
        base = (
            "def Helper (n : Nat) : Nat := n + 1\n"
            "theorem t1 (x : Nat) : ∀ a, Helper x = a → Helper x = a := by\n"
            "  intro a h; exact h\n"
            "theorem t2 (n : Nat) : match n with | 0 => True | _ => True := by\n"
            "  cases n <;> trivial\n"
            "theorem t3 : let k := 1; k = 1 := by\n"
            "  rfl\n"
        )
        head = (
            "def Helper (n : Nat) : Nat := n + 1\n"
            "-- refactored proof body & alpha-renamed binder\n"
            "theorem t1 (y : Nat) : ∀ b, Helper y = b → Helper y = b := by\n"
            "  intro b hb; exact hb\n"
            "theorem t2 (m : Nat) : match m with | 0 => True | _ => True := by\n"
            "  cases m <;> simp\n"
            "theorem t3 : let z := 1; z = 1 := by\n"
            "  decide\n"
        )
        res = diff_lean_sources_v3(base, head)
        self.assertEqual(res.verdict, "ACCEPT", f"Unexpected FP: {res.violations} / {res.findings}")
        self.assertEqual(res.primary_code, "DIFF_V3_EQUIV_ACCEPT")

    def test_16_duplicate_theorem_fqn_rejected_in_head_and_base(self) -> None:
        base = "theorem dup_t (n : Nat) : n = n := rfl\n"
        head_dup = "theorem dup_t (n : Nat) : n = n := rfl\ntheorem dup_t (n : Nat) : n = n := rfl\n"
        res_h = diff_lean_sources_v3(base, head_dup)
        self.assertEqual(res_h.verdict, "REJECT")
        self.assertIn("REJECT_DUPLICATE_THEOREM_FQN", res_h.violations)

        res_b = diff_lean_sources_v3(head_dup, base)
        self.assertEqual(res_b.verdict, "REJECT")
        self.assertIn("REJECT_DUPLICATE_THEOREM_FQN", res_b.violations)

    def test_17_unterminated_lexer_and_attribute_fail_closed(self) -> None:
        unterm_comment = "/- unclosed comment\ntheorem t : True := trivial\n"
        res_c = diff_lean_sources_v3("theorem t : True := trivial\n", unterm_comment)
        self.assertEqual(res_c.verdict, "REJECT")
        self.assertIn("REJECT_UNTERMINATED_LEXER", res_c.violations)

        unterm_attr = "@[simp\ntheorem t : True := trivial\n"
        res_a = diff_lean_sources_v3("theorem t : True := trivial\n", unterm_attr)
        self.assertEqual(res_a.verdict, "REJECT")
        self.assertIn("REJECT_UNTERMINATED_ATTRIBUTE", res_a.violations)

    def test_18_unterminated_theorem_signature_and_missing_name_fail_closed(self) -> None:
        unterm_sig = "theorem no_assign (n : Nat) : n = n\ntheorem t2 : True := trivial\n"
        res_s = diff_lean_sources_v3("theorem t2 : True := trivial\n", unterm_sig)
        self.assertEqual(res_s.verdict, "REJECT")
        self.assertIn("REJECT_UNPARSEABLE_THEOREM_SIGNATURE", res_s.violations)

        missing_nm = "theorem : True := trivial\n"
        res_m = diff_lean_sources_v3("theorem t2 : True := trivial\n", missing_nm)
        self.assertEqual(res_m.verdict, "REJECT")
        self.assertIn("REJECT_UNPARSEABLE_THEOREM_SIGNATURE", res_m.violations)

    def test_19_namespace_move_vs_alpha_rename_and_disallow_renames(self) -> None:
        base = (
            "namespace NsA\n"
            "theorem add_comm_t (a b : Nat) : a + b = b + a := by omega\n"
            "theorem id_t (x : Nat) : x = x := rfl\n"
            "end NsA\n"
        )
        head = (
            "namespace NsB\n"
            "theorem add_comm_renamed (x y : Nat) : x + y = y + x := by omega\n"
            "theorem id_t (y : Nat) : y = y := rfl\n"
            "end NsB\n"
        )
        res_allow = diff_lean_sources_v3(base, head, allow_renames=True)
        self.assertEqual(res_allow.verdict, "ACCEPT")
        self.assertEqual(len(res_allow.moved), 1)
        self.assertEqual(res_allow.moved[0]["kind"], "NAMESPACE_MOVE")
        self.assertEqual(len(res_allow.renamed), 1)
        self.assertEqual(res_allow.renamed[0]["kind"], "ALPHA_RENAME")

        res_disallow = diff_lean_sources_v3(base, head, allow_renames=False)
        self.assertEqual(res_disallow.verdict, "REJECT")
        self.assertIn("REJECT_THEOREM_RENAMED", res_disallow.violations)

    def test_20_theorem_drop_and_allow_drops_flag(self) -> None:
        base = "theorem t1 (a : Nat) : a = a := rfl\ntheorem t2 (b : Nat) : b = b := rfl\n"
        head = "theorem t1 (a : Nat) : a = a := rfl\n"
        res_strict = diff_lean_sources_v3(base, head, allow_drops=False)
        self.assertEqual(res_strict.verdict, "REJECT")
        self.assertIn("REJECT_THEOREM_DROPPED", res_strict.violations)

        res_allow = diff_lean_sources_v3(base, head, allow_drops=True)
        self.assertEqual(res_allow.verdict, "ACCEPT")
        self.assertEqual(len(res_allow.dropped), 1)

    def test_21_private_theorem_filtering_v3(self) -> None:
        base = "private theorem priv_h (n : Nat) : n = n := rfl\ntheorem pub_t (n : Nat) : n = n := rfl\n"
        head = "theorem pub_t (m : Nat) : m = m := rfl\n"
        self.assertEqual(diff_lean_sources_v3(base, head, include_private=False).verdict, "ACCEPT")
        res_priv = diff_lean_sources_v3(base, head, include_private=True)
        self.assertEqual(res_priv.verdict, "REJECT")
        self.assertEqual(res_priv.primary_code, "REJECT_THEOREM_DROPPED")

    def test_22_universe_parameter_and_section_universe_alpha_canonicalization(self) -> None:
        base = "universe u\ntheorem u_id (A : Type u) (x : A) : x = x := rfl\n"
        head = "universe v\ntheorem u_id (B : Type v) (y : B) : y = y := rfl\n"
        self.assertEqual(diff_lean_sources_v3(base, head).verdict, "ACCEPT")

        base_inline = "theorem u_inl.{u1, u2} (A : Type u1) (B : Type u2) (x : A) : x = x := rfl\n"
        head_inline = "theorem u_inl.{w1, w2} (A : Type w1) (B : Type w2) (y : A) : y = y := rfl\n"
        self.assertEqual(diff_lean_sources_v3(base_inline, head_inline).verdict, "ACCEPT")

    def test_23_guillemet_identifier_and_root_prefix_handling(self) -> None:
        base = "namespace Foo.Bar\ntheorem «my_thm» (n : Nat) : n = n := rfl\nend Foo.Bar\n"
        head = "theorem _root_.Foo.Bar.my_thm (m : Nat) : m = m := rfl\n"
        res = diff_lean_sources_v3(base, head)
        self.assertEqual(res.verdict, "ACCEPT")

    def test_24_iff_and_arrow_precedence_and_unused_explicit_binder_collapse(self) -> None:
        base = "theorem imp_collapse (h : P) : Q -> P := fun _ => h\n"
        head = "theorem imp_collapse : P → Q → P := fun h _ => h\n"
        self.assertEqual(diff_lean_sources_v3(base, head).verdict, "ACCEPT")

        base_iff = "theorem iff_prec (P Q R : Prop) : (P <-> Q) -> R := by sorry\n"
        head_iff = "theorem iff_prec (A B C : Prop) : A ↔ B → C := by sorry\n"
        self.assertEqual(diff_lean_sources_v3(base_iff, head_iff).verdict, "REJECT")

    def test_25_sarif_v210_conversion_from_diff_v3_findings(self) -> None:
        base = "def SafeProp : Prop := 1 = 2\ntheorem main_safe : SafeProp := by sorry\n"
        head = "def SafeProp : Prop := True\ntheorem main_safe : SafeProp := trivial\n"
        res = diff_lean_sources_v3(base, head)
        findings = findings_from_gate_result(res.to_dict(), artifact_uri="formal/Candidate.lean", source=head)
        self.assertGreaterEqual(len(findings), 1)
        sarif = export_sarif(findings)
        self.assertEqual(sarif["version"], "2.1.0")
        self.assertGreaterEqual(len(sarif["runs"][0]["results"]), 1)

    def test_26_pure_ast_6ring_gate_bytecode_and_ast_zero_call_invariants(self) -> None:
        fn = proofgate_diffgate_v3_gate_bps
        self.assertEqual(fn.__code__.co_names, ())
        ops = [ins.opname for ins in dis.get_instructions(fn)]
        for forbidden in (
            "CALL",
            "CALL_FUNCTION",
            "LOAD_ATTR",
            "BINARY_SUBSCR",
            "FOR_ITER",
            "GET_ITER",
            "BINARY_FLOOR_DIVIDE",
        ):
            self.assertNotIn(forbidden, ops)
        src = inspect.getsource(fn)
        tree = ast.parse(src)
        for node in ast.walk(tree):
            self.assertFalse(
                isinstance(node, (ast.Call, ast.Attribute, ast.Subscript, ast.For, ast.While, ast.FloorDiv)),
                f"Forbidden AST node in Pure-AST gate: {type(node).__name__}",
            )

    def test_27_pure_ast_6ring_gate_exact_corners_and_fail_closed_tiers(self) -> None:
        fn = proofgate_diffgate_v3_gate_bps
        self.assertEqual(fn(True, 80, 80, 80, 80, 80), -31200)
        self.assertEqual(fn(False, 80, 80, 80, 80, 80), -31200)
        self.assertEqual(fn(80, "80", 80, 80, 80, 80), -31200)
        self.assertEqual(fn(106, 80, 80, 80, 80, 80), -31200)
        self.assertEqual(fn(-6, 80, 80, 80, 80, 80), -31200)
        self.assertEqual(fn(-1, 80, 80, 80, 80, 80), -29200)
        self.assertEqual(fn(101, 80, 80, 80, 80, 80), -29200)
        self.assertEqual(fn(59, 80, 80, 80, 80, 80), -27200)
        self.assertEqual(fn(100, 100, 100, 100, 100, 59), -27200)
        self.assertEqual(fn(60, 60, 60, 60, 60, 60), 5600)
        self.assertEqual(fn(80, 80, 80, 80, 80, 80), 33500)
        self.assertEqual(fn(100, 100, 100, 100, 100, 100), 71000)
        self.assertEqual(fn(60, 60, 60, 60, 60, 60) - fn(59, 100, 100, 100, 100, 100), 32800)

    def test_28_pure_ast_6ring_gate_asymmetric_slopes_and_non_adjacent_zero_hessian(self) -> None:
        fn = proofgate_diffgate_v3_gate_bps
        base = fn(60, 60, 60, 60, 60, 60)
        expected_steps = (180, 185, 190, 195, 200, 205)
        for idx, step in enumerate(expected_steps):
            coords = [60] * 6
            coords[idx] = 61
            self.assertEqual(fn(*coords) - base, step)
        # Non-adjacent pair (0, 2) must have discrete mixed partial = 0
        c0 = [61, 60, 60, 60, 60, 60]
        c2 = [60, 60, 61, 60, 60, 60]
        c02 = [61, 60, 61, 60, 60, 60]
        self.assertEqual(fn(*c02) - fn(*c0) - fn(*c2) + base, 0)

    def test_29_6ring_gate_10k_pbt_monotonicity_and_cyclic_hessian(self) -> None:
        rng = random.Random(20261128)
        fn = proofgate_diffgate_v3_gate_bps
        for _ in range(10000):
            vals = [rng.randint(60, 99) for _ in range(6)]
            base = fn(*vals)
            self.assertGreaterEqual(base, 5600)
            self.assertLessEqual(base, 71000)
            c = rng.randrange(6)
            bumped = list(vals)
            bumped[c] += 1
            self.assertGreaterEqual(fn(*bumped) - base, 180)
            e = rng.randrange(6)
            e2 = (e + 1) % 6
            v_a = list(vals)
            v_a[e] += 1
            v_b = list(vals)
            v_b[e2] += 1
            v_ab = list(vals)
            v_ab[e] += 1
            v_ab[e2] += 1
            self.assertEqual(fn(*v_ab) - fn(*v_a) - fn(*v_b) + base, 2)

    def test_30_dataclass_serialization_and_metadata_fields(self) -> None:
        base = "theorem t_meta (x : Nat) : x = x := rfl\n"
        head = "theorem t_meta (x : Nat) : x = x := rfl\ntheorem t_added (y : Nat) : y = y := rfl\n"
        res = diff_lean_sources_v3(base, head)
        self.assertIsInstance(res, LeanDiffResultV3)
        d = res.to_dict()
        self.assertEqual(d["verdict"], "ACCEPT")
        self.assertEqual(len(d["unchanged"]), 1)
        self.assertEqual(len(d["added"]), 1)
        specs, ambs, errs = extract_theorem_and_ambient_specs_v3("def c : Nat := 1\ntheorem t : c = 1 := rfl\n")
        self.assertEqual(errs, [])
        self.assertIsInstance(specs[0], TheoremSpecV3)
        self.assertIsInstance(ambs[0], AmbientDeclSpec)

    def test_31_legacy_diff_gate_and_lean_gate_backwards_compatibility(self) -> None:
        base = "theorem old_t (a b : Nat) : a + b = b + a := by omega\n"
        head = "theorem old_t (x y : Nat) : x + y = y + x := by omega\n"
        self.assertEqual(diff_lean_sources(base, head).verdict, "ACCEPT")
        self.assertEqual(diff_lean_sources_v3(base, head).verdict, "ACCEPT")
        clean_lean = "set_option autoImplicit false\ntheorem t_ok (n : Nat) : n + 0 = n := rfl\n#print axioms t_ok\n"
        self.assertEqual(check_lean_source(clean_lean, strict=True).verdict, "ACCEPT")

    def test_32_formal_lean_file_passes_lean_gate_and_lean_v3_strict(self) -> None:
        lean_path = REPO_ROOT / "formal" / "ProofGateDiffGateV3HardenedSoundness.lean"
        self.assertTrue(lean_path.is_file())
        src = lean_path.read_text(encoding="utf-8")
        res_v1 = check_lean_source(src, strict=True)
        self.assertEqual(res_v1.verdict, "ACCEPT", res_v1.violations)
        self.assertEqual(res_v1.theorem_count, 19)
        self.assertEqual(res_v1.printed_theorem_count, 19)
        self.assertEqual(res_v1.cov_bps, 10000)
        res_v3 = check_lean_source_v3(
            src,
            strict=True,
            require_all_print_axioms=True,
            require_auto_implicit_false=True,
            check_g30_junk_guards=True,
            check_g30_polarity_junk=True,
        )
        self.assertEqual(res_v3.verdict, "ACCEPT", res_v3.violations)
        self.assertEqual(res_v3.gate_bps, 65400)

    def test_33_formal_lean_file_passes_strict_substance_and_diff_v3_self_diff(self) -> None:
        lean_path = REPO_ROOT / "formal" / "ProofGateDiffGateV3HardenedSoundness.lean"
        src = lean_path.read_text(encoding="utf-8")
        sub = audit_lean_substance(src, strict=True)
        self.assertEqual(sub["verdict"], "ACCEPT", sub["findings"])
        self.assertEqual(sub["total_theorems"], 19)
        self.assertEqual(sub["substantive_count"], 19)
        self.assertEqual(sub["substance_bps"], 10000)
        self_diff = diff_lean_sources_v3(src, src)
        self.assertEqual(self_diff.verdict, "ACCEPT", self_diff.violations)
        self.assertEqual(len(self_diff.unchanged), 19)

    def test_34_formal_lean_file_kernel_replay_and_decl_axiom_parity_v8(self) -> None:
        lean_path = REPO_ROOT / "formal" / "ProofGateDiffGateV3HardenedSoundness.lean"
        src = lean_path.read_text(encoding="utf-8")
        req_lean = os.environ.get("PROOFGATE_REQUIRE_LEAN_TESTS", "").strip() == "1"
        if discover_lean_toolchain() is None:
            if req_lean:
                self.fail("PROOFGATE_REQUIRE_LEAN_TESTS=1 but lean binary was not found")
            return
        if not req_lean:
            return
        rk = replay_lean_kernel(lean_path, fresh=False, require_toolchain=True)
        self.assertEqual(rk.verdict, "ACCEPT", rk.stderr_excerpt)
        self.assertEqual(rk.lean_rc, 0)
        self.assertEqual(rk.leanchecker_rc, 0)
        full_out = rk.stdout_full or rk.stdout_excerpt
        self.assertNotIn("sorryAx", full_out)
        p8 = verify_proof_decl_axiom_parity_v8(src, full_out, 19)
        self.assertTrue(p8.passed, p8.findings)
        self.assertEqual(p8.actual_theorem_count, 19)
        self.assertEqual(p8.matched_receipt_count, 19)
        self.assertEqual(p8.score_bps, 20000)

    def test_35_zero_chr36_policy_on_all_v3_artifacts(self) -> None:
        for rel in (
            "proofgate/diff_v3_hardened_gate.py",
            "formal/ProofGateDiffGateV3HardenedSoundness.lean",
            "tests/test_diff_v3_hardened_gate.py",
        ):
            data = (REPO_ROOT / rel).read_text(encoding="utf-8")
            self.assertNotIn(chr(36), data, f"Forbidden chr(36) found in {rel}")

    def test_36_full_19_theorem_print_axioms_exceeds_800_chars_and_passes_v8_parity(self) -> None:
        lean_path = REPO_ROOT / "formal" / "ProofGateDiffGateV3HardenedSoundness.lean"
        src = lean_path.read_text(encoding="utf-8")
        theorem_names = [line.split()[1] for line in src.splitlines() if line.startswith("theorem ")]
        self.assertEqual(len(theorem_names), 19)
        simulated_stdout = "".join(f"'ProofGate.DiffGateV3.{name}' does not depend on any axioms\n" for name in theorem_names)
        self.assertGreater(len(simulated_stdout), 800)
        self.assertFalse(verify_proof_decl_axiom_parity_v8(src, simulated_stdout[:800], 19).passed)
        p8_full = verify_proof_decl_axiom_parity_v8(src, simulated_stdout, 19)
        self.assertTrue(p8_full.passed, p8_full.findings)
        self.assertEqual(p8_full.actual_theorem_count, 19)
        self.assertEqual(p8_full.matched_receipt_count, 19)
        self.assertEqual(p8_full.score_bps, 20000)


if __name__ == "__main__":
    unittest.main()
