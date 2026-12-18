# SPDX-License-Identifier: MIT
"""Unittest/Pytest suite for ProofGate SpecBridgeAudit (PG-SPECBRIDGE-01 v2.0.0, zero ast.Assert, zero chr(36))."""
from __future__ import annotations

import ast
from pathlib import Path
import unittest

import proofgate.spec_bridge_audit_gate as spec_bridge_mod
from proofgate.spec_bridge_audit_gate import (
    SPEC_BRIDGE_RULE_ID,
    SPEC_BRIDGE_STATUS_ORPHAN,
    SPEC_BRIDGE_VERSION,
    SPEC_BRIDGE_VIOLATION_CODE,
    audit_spec_bridge,
)


class TestSpecBridgeAuditGate(unittest.TestCase):
    def test_01_detects_trt830a2b26_orphan_decide_proxy(self) -> None:
        orphan_lean = """
set_option autoImplicit false

def hasSidonAux (n k cur : Nat) (acc diffs : List Nat) : Bool :=
  if acc.length == k then true
  else if cur > n then false
  else false

theorem no_sidon_10_5 : hasSidonAux 10 5 1 [] [] = false := by decide
"""
        res = audit_spec_bridge(orphan_lean)
        self.assertEqual(res["verdict"], "REJECT")
        self.assertFalse(res["passed"])
        self.assertEqual(res["exit_code"], 2)
        self.assertEqual(res["primary_code"], SPEC_BRIDGE_VIOLATION_CODE)
        self.assertEqual(res["orphan_proxies"], ["no_sidon_10_5"])
        self.assertEqual(len(res["findings"]), 1)
        self.assertEqual(res["findings"][0]["rule_id"], SPEC_BRIDGE_RULE_ID)
        self.assertEqual(res["findings"][0]["status"], SPEC_BRIDGE_STATUS_ORPHAN)
        self.assertEqual(res["findings"][0]["local_bool_defs"], ("hasSidonAux",))

    def test_02_detects_kernel_rfl_and_of_reduce_bool_axiom_b5(self) -> None:
        sneaky_lean = """
set_option autoImplicit false

def checkBound (n : Nat) : Bool := n < 5

theorem checkBound_10 : checkBound 10 = false := rfl
"""
        # B5: Even without axiom metadata, kernel rfl on local Bool helper is caught.
        caught_rfl = audit_spec_bridge(sneaky_lean)
        self.assertEqual(caught_rfl["verdict"], "REJECT")
        self.assertEqual(caught_rfl["exit_code"], 2)
        self.assertEqual(caught_rfl["orphan_proxies"], ["checkBound_10"])

        # With kernel Lean.ofReduceBool axiom reported, uses_of_reduce_bool_axiom is True.
        caught_ax = audit_spec_bridge(
            sneaky_lean,
            theorem_axioms={"checkBound_10": ["propext", "Lean.ofReduceBool"]},
        )
        self.assertEqual(caught_ax["verdict"], "REJECT")
        self.assertEqual(caught_ax["exit_code"], 2)
        self.assertEqual(caught_ax["orphan_proxies"], ["checkBound_10"])
        self.assertTrue(caught_ax["findings"][0]["uses_of_reduce_bool_axiom"])

    def test_03_accepts_sound_bridge_and_rejects_sorry_bridge_b6(self) -> None:
        sound_bridged_lean = """
set_option autoImplicit false

def IsSidon (A : List Nat) : Prop := A.length <= 4

def hasSidonAux (n k : Nat) : Bool := false

theorem aux_eval : hasSidonAux 10 5 = false := by decide

theorem aux_sound (h : hasSidonAux 10 5 = false) : forall A : List Nat, IsSidon A -> A.length <= 4 := by
  intro A hA
  exact hA

theorem sidon_f10_upper : forall A : List Nat, IsSidon A -> A.length <= 4 :=
  aux_sound aux_eval
"""
        ok = audit_spec_bridge(sound_bridged_lean)
        self.assertEqual(ok["verdict"], "ACCEPT")
        self.assertTrue(ok["passed"])
        self.assertEqual(ok["exit_code"], 0)
        self.assertEqual(ok["proxy_theorems"], ["aux_eval"])
        self.assertIn("sidon_f10_upper", ok["declarative_sinks"])
        self.assertEqual(ok["orphan_proxies"], [])

        sorry_bridged_lean = """
set_option autoImplicit false

def IsSidon (A : List Nat) : Prop := A.length <= 4

def hasSidonAux (n k : Nat) : Bool := false

theorem aux_eval : hasSidonAux 10 5 = false := by decide

theorem aux_sound : hasSidonAux 10 5 = false -> forall A : List Nat, IsSidon A -> A.length <= 4 := by
  sorry

theorem sidon_f10_upper : forall A : List Nat, IsSidon A -> A.length <= 4 :=
  aux_sound aux_eval
"""
        bad = audit_spec_bridge(sorry_bridged_lean)
        self.assertEqual(bad["verdict"], "REJECT")
        self.assertEqual(bad["exit_code"], 2)
        self.assertEqual(bad["orphan_proxies"], ["aux_eval"])
        self.assertIn("aux_sound", bad["unsound_theorems"])
        self.assertIn("sidon_f10_upper", bad["unsound_theorems"])

    def test_04_ignores_comments_and_strings_and_benign_rfl(self) -> None:
        commented_lean = """
/- def fakeBool (n : Nat) : Bool := true
   theorem fake_thm : fakeBool 1 = true := by decide -/
set_option autoImplicit false

def msg : String := "def fakeBool2 : Bool := false; theorem t : fakeBool2 = false := by decide"

theorem real_decl (n : Nat) : n = n := rfl
"""
        res = audit_spec_bridge(commented_lean)
        self.assertEqual(res["verdict"], "ACCEPT")
        self.assertEqual(res["local_bool_defs"], [])
        self.assertEqual(res["orphan_proxies"], [])

    def test_05_b1_b2_b3_b4_bypasses_all_rejected(self) -> None:
        cases = {
            "B1_arrow": "def f : Nat \u2192 Nat \u2192 Bool := fun _ _ => false\ntheorem t : f 1 2 = false := by decide\n",
            "B2_multiline": "def f\n  (a : Nat)\n  (b : Nat)\n  : Bool :=\n  false\ntheorem t : f 1 2 = false := by decide\n",
            "B3_decoy_true": "def f (a : Nat) : Bool := false\ntheorem t : f 1 = false := by decide\ntheorem decoy : True := by\n  have _ := t\n  trivial\n",
            "B3_dead_named": "def f (a : Nat) : Bool := false\ntheorem t : f 1 = false := by decide\ntheorem decoy2 (n : Nat) : n + 0 = n := by\n  have unused_h := t\n  exact Nat.add_zero n\n",
            "B4_example": "def f (a : Nat) : Bool := false\nexample : f 1 = false := by decide\n",
        }
        for label, src in cases.items():
            with self.subTest(case=label):
                res = audit_spec_bridge(src)
                self.assertEqual(res["verdict"], "REJECT")
                self.assertEqual(res["exit_code"], 2)
                self.assertGreaterEqual(len(res["orphan_proxies"]), 1)

    def test_06_sidon_f10_pigeonhole_lean_passes_spec_bridge_audit(self) -> None:
        for parent in Path(__file__).resolve().parents:
            lean_file = parent / "SidonF10Pigeonhole.lean"
            if lean_file.is_file():
                res = audit_spec_bridge(lean_file.read_text(encoding="utf-8"))
                self.assertEqual(res["verdict"], "ACCEPT")
                self.assertEqual(res["exit_code"], 0)
                self.assertEqual(res["orphan_proxies"], [])
                self.assertEqual(res["version"], SPEC_BRIDGE_VERSION)
                break

    def test_07_zero_chr36_and_zero_ast_assert(self) -> None:
        for p in (
            Path(spec_bridge_mod.__file__).resolve(),
            Path(__file__).resolve(),
        ):
            text = p.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), text, f"chr(36) found in {p}")
            tree = ast.parse(text)
            asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(len(asserts), 0, f"ast.Assert found in {p}")


    def test_08_b1_b6_rejected_end_to_end_via_lean_gate_cli_and_action_runner(self) -> None:
        import io
        import os
        import tempfile
        from contextlib import redirect_stdout
        from unittest.mock import patch

        from proofgate.action_runner import run_from_env
        from proofgate.cli import main as cli_main
        from proofgate.lean_gate import check_lean_source

        nl = chr(10)
        companion = "theorem helper_zero (n : Nat) : n + 0 = n := Nat.add_zero n" + nl + "#print axioms helper_zero" + nl
        b1_b6_vectors = {
            "B1_arrow": (
                "set_option autoImplicit false" + nl
                + companion
                + "def f : Nat " + chr(0x2192) + " Nat " + chr(0x2192) + " Bool := fun a b => a < b" + nl
                + "theorem t : f 5 2 = false := by decide" + nl
                + "#print axioms t" + nl
            ),
            "B2_multiline": (
                "set_option autoImplicit false" + nl
                + companion
                + "def f" + nl + "  (a : Nat)" + nl + "  (b : Nat)" + nl + "  : Bool :=" + nl + "  a < b" + nl
                + "theorem t : f 5 2 = false := by decide" + nl
                + "#print axioms t" + nl
            ),
            "B3_decoy_true": (
                "set_option autoImplicit false" + nl
                + companion
                + "def f (a : Nat) : Bool := a < 5" + nl
                + "theorem t : f 10 = false := by decide" + nl
                + "theorem decoy : True := by" + nl + "  have _ := t" + nl + "  trivial" + nl
                + "#print axioms t" + nl + "#print axioms decoy" + nl
            ),
            "B4_example": (
                "set_option autoImplicit false" + nl
                + companion
                + "def f (a : Nat) : Bool := a < 5" + nl
                + "example : f 10 = false := by decide" + nl
            ),
            "B5_kernel_rfl": (
                "set_option autoImplicit false" + nl
                + companion
                + "def checkBound (n : Nat) : Bool := n < 5" + nl
                + "theorem checkBound_10 : checkBound 10 = false := rfl" + nl
                + "#print axioms checkBound_10" + nl
            ),
            "B6_unsound_bridge": (
                "set_option autoImplicit false" + nl
                + "def IsSidon (A : List Nat) : Prop := A.length <= 4" + nl
                + "def hasSidonAux (n k : Nat) : Bool := n < k" + nl
                + "theorem aux_eval : hasSidonAux 10 5 = false := by decide" + nl
                + "theorem aux_sound (h : hasSidonAux 10 5 = false) : forall A : List Nat, IsSidon A -> A.length <= 4 := by" + nl + "  sorry" + nl
                + "theorem sidon_f10_upper : forall A : List Nat, IsSidon A -> A.length <= 4 :=" + nl + "  aux_sound aux_eval" + nl
                + "#print axioms aux_eval" + nl + "#print axioms aux_sound" + nl + "#print axioms sidon_f10_upper" + nl
            ),
        }

        with tempfile.TemporaryDirectory() as td:
            for label, src in b1_b6_vectors.items():
                with self.subTest(vector=label):
                    lg_res = check_lean_source(src, check_spec_bridge=True)
                    self.assertEqual(lg_res.verdict, "REJECT")
                    self.assertIn(SPEC_BRIDGE_VIOLATION_CODE, lg_res.violations)

                    lf = Path(td) / f"{label}.lean"
                    lf.write_text(src, encoding="utf-8")

                    buf_cli = io.StringIO()
                    with redirect_stdout(buf_cli):
                        rc_cli = cli_main(["check-lean", "--spec-bridge", str(lf), "--format", "json"])
                    self.assertEqual(rc_cli, 1)
                    self.assertIn(SPEC_BRIDGE_VIOLATION_CODE, buf_cli.getvalue())

                    buf_sb = io.StringIO()
                    with redirect_stdout(buf_sb):
                        rc_sb = cli_main(["check-spec-bridge", str(lf), "--format", "json"])
                    self.assertEqual(rc_sb, 1)
                    self.assertIn(SPEC_BRIDGE_VIOLATION_CODE, buf_sb.getvalue())

            b1_file = Path(td) / "B1_arrow.lean"
            with patch.dict(os.environ, {"INPUT_MODE": "check-spec-bridge", "INPUT_TARGET": str(b1_file), "INPUT_FORMAT": "json"}, clear=False):
                buf_ar1 = io.StringIO()
                with redirect_stdout(buf_ar1):
                    rc_ar1 = run_from_env()
                self.assertEqual(rc_ar1, 1)
                self.assertIn(SPEC_BRIDGE_VIOLATION_CODE, buf_ar1.getvalue())

            with patch.dict(os.environ, {"INPUT_MODE": "check-lean", "INPUT_TARGET": str(b1_file), "INPUT_SPEC_BRIDGE": "true", "INPUT_FORMAT": "json"}, clear=False):
                buf_ar2 = io.StringIO()
                with redirect_stdout(buf_ar2):
                    rc_ar2 = run_from_env()
                self.assertEqual(rc_ar2, 1)
                self.assertIn(SPEC_BRIDGE_VIOLATION_CODE, buf_ar2.getvalue())

    def test_09_b3_multiline_anon_chained_and_b6_local_axiom_bypasses_rejected(self) -> None:
        bypasses = {
            "B3_multiline_wildcard": (
                "def checkBound (n : Nat) : Bool := n < 5\n"
                "theorem proxy_ok : checkBound 10 = false := by decide\n"
                "theorem decoy_sink : 1 + 1 = 2 := by\n"
                "  have _ :=\n"
                "    proxy_ok\n"
                "  omega\n"
            ),
            "B3_anon_have_this_unused": (
                "def checkBound (n : Nat) : Bool := n < 5\n"
                "theorem proxy_ok : checkBound 10 = false := by decide\n"
                "theorem decoy_sink : 1 + 1 = 2 := by\n"
                "  have : checkBound 10 = false := proxy_ok\n"
                "  omega\n"
            ),
            "B3_chained_unused_bindings": (
                "def checkBound (n : Nat) : Bool := n < 5\n"
                "theorem proxy_ok : checkBound 10 = false := by decide\n"
                "theorem decoy_sink : 1 + 1 = 2 := by\n"
                "  have h1 := proxy_ok\n"
                "  have h2 := h1\n"
                "  omega\n"
            ),
            "B6_local_axiom_bridge": (
                "def MyProp : Prop := 1 + 1 = 2\n"
                "def checkBound (n : Nat) : Bool := n < 5\n"
                "theorem proxy_ok : checkBound 10 = false := by decide\n"
                "axiom fake_bridge : checkBound 10 = false -> MyProp\n"
                "theorem sink : MyProp := fake_bridge proxy_ok\n"
            ),
        }
        for label, src in bypasses.items():
            with self.subTest(bypass=label):
                res = audit_spec_bridge(src)
                self.assertEqual(res["verdict"], "REJECT", f"{label} bypassed gate with ACCEPT")
                self.assertEqual(res["exit_code"], 2)
                self.assertIn("proxy_ok", res["orphan_proxies"])

        sound_controls = {
            "sound_multiline_used_binding": (
                "def MyProp : Prop := 1 + 1 = 2\n"
                "def checkBound (n : Nat) : Bool := n < 5\n"
                "theorem proxy_ok : checkBound 10 = false := by decide\n"
                "theorem sound_bridge (h : checkBound 10 = false) : MyProp := rfl\n"
                "theorem real_sink : MyProp := by\n"
                "  have h :=\n"
                "    proxy_ok\n"
                "  exact sound_bridge h\n"
            ),
            "sound_anon_have_this_used": (
                "def MyProp : Prop := 1 + 1 = 2\n"
                "def checkBound (n : Nat) : Bool := n < 5\n"
                "theorem proxy_ok : checkBound 10 = false := by decide\n"
                "theorem sound_bridge (h : checkBound 10 = false) : MyProp := rfl\n"
                "theorem real_sink : MyProp := by\n"
                "  have : checkBound 10 = false := proxy_ok\n"
                "  exact sound_bridge this\n"
            ),
            "sound_chained_used_bindings": (
                "def MyProp : Prop := 1 + 1 = 2\n"
                "def checkBound (n : Nat) : Bool := n < 5\n"
                "theorem proxy_ok : checkBound 10 = false := by decide\n"
                "theorem sound_bridge (h : checkBound 10 = false) : MyProp := rfl\n"
                "theorem real_sink : MyProp := by\n"
                "  have h1 := proxy_ok\n"
                "  have h2 := h1\n"
                "  exact sound_bridge h2\n"
            ),
        }
        for label, src in sound_controls.items():
            with self.subTest(control=label):
                res = audit_spec_bridge(src)
                self.assertEqual(res["verdict"], "ACCEPT", f"{label} caused false rejection")
                self.assertEqual(res["exit_code"], 0)
                self.assertEqual(res["orphan_proxies"], [])

    def test_10_residual_b1_b6_accept_bypasses_rejected_and_controls_accepted(self) -> None:
        """Tur 22 B1-B6 residual ACCEPT bypasses must REJECT; sound controls must ACCEPT."""
        attacks = {
            "B1_qualified_def_short_call": (
                "def MyMod.check_b1 (n : Nat) : Bool := n == 0\n"
                "open MyMod in\n"
                "theorem proxy_b1 : check_b1 0 = true := by decide\n"
            ),
            "B1_root_bool_ret": (
                "def check_b1_root (n : Nat) : _root_.Bool := n == 0\n"
                "theorem proxy_b1_root : check_b1_root 0 = true := by decide\n"
            ),
            "B2_default_param_bool_def": (
                "def check_b2 (n : Nat := 0) : Bool := n == 0\n"
                "theorem proxy_b2 : check_b2 0 = true := by decide\n"
            ),
            "B2_sameline_nested_attr_def": (
                "@[simp [Nat.add_zero]] def check_b2_attr (n : Nat) : Bool := n == 0\n"
                "theorem proxy_b2_attr : check_b2_attr 0 = true := by decide\n"
            ),
            "B3_inline_by_dead_have": (
                "def check_b3 (n : Nat) : Bool := n == 0\n"
                "theorem proxy_b3 : check_b3 0 = true := by decide\n"
                "theorem sink_b3 (P : Prop) (hp : P) : P := by have _ := proxy_b3\n"
                "  exact hp\n"
            ),
            "B3_trivial_conj_sink": (
                "def check_b3_triv (n : Nat) : Bool := n == 0\n"
                "theorem proxy_b3_triv : check_b3_triv 0 = true := by decide\n"
                "theorem sink_b3_triv : True /" + chr(92) + " True := by\n"
                "  have h := proxy_b3_triv\n"
                "  exact And.intro (by cases h; trivial) trivial\n"
            ),
            "B4_default_param_proxy_thm": (
                "def check_b4 (n : Nat) : Bool := n == 0\n"
                "theorem proxy_b4 (n : Nat := 0) : check_b4 n = true := by decide\n"
            ),
            "B5_bv_decide_proxy": (
                "def check_b5 (n : Nat) : Bool := n == 0\n"
                "theorem proxy_b5 : check_b5 0 = true := by bv_decide\n"
            ),
            "B6_unsound_def_helper_bridge": (
                "def check_b6 (n : Nat) : Bool := n == 0\n"
                "theorem proxy_b6 : check_b6 0 = true := by decide\n"
                "def cheat_b6 (P : Prop) : P := sorry\n"
                "theorem sink_b6 (P : Prop) : P := by\n"
                "  have h := proxy_b6\n"
                "  exact (fun _ => cheat_b6 P) h\n"
            ),
        }
        for label, src in attacks.items():
            with self.subTest(attack=label):
                res = audit_spec_bridge(src)
                self.assertEqual(res["verdict"], "REJECT", f"{label} bypassed gate with ACCEPT")
                self.assertEqual(res["exit_code"], 2)
                self.assertTrue(res["orphan_proxies"], f"{label} missing orphan_proxies")

        sound_controls = {
            "sound_qualified_bool_bridged": (
                "def MyProp : Prop := 1 + 1 = 2\n"
                "def MyMod.check_ok (n : Nat) : Bool := n == 0\n"
                "theorem proxy_ok : MyMod.check_ok 0 = true := by decide\n"
                "theorem bridge_ok (h : MyMod.check_ok 0 = true) : MyProp := rfl\n"
                "theorem real_sink : MyProp := by exact bridge_ok proxy_ok\n"
            ),
            "sound_default_param_bridged": (
                "def MyProp : Prop := 1 + 1 = 2\n"
                "def check_ok (n : Nat := 0) : Bool := n == 0\n"
                "theorem proxy_ok (n : Nat := 0) : check_ok n = true := by decide\n"
                "theorem bridge_ok (h : check_ok 0 = true) : MyProp := rfl\n"
                "theorem real_sink : MyProp := by\n"
                "  have h := proxy_ok 0\n"
                "  exact bridge_ok h\n"
            ),
            "sound_clean_def_helper": (
                "def MyProp : Prop := 1 + 1 = 2\n"
                "def check_ok (n : Nat) : Bool := n == 0\n"
                "theorem proxy_ok : check_ok 0 = true := by decide\n"
                "def clean_helper : MyProp := rfl\n"
                "theorem real_sink : MyProp := by\n"
                "  have h := proxy_ok\n"
                "  exact (fun _ => clean_helper) h\n"
            ),
        }
        for label, src in sound_controls.items():
            with self.subTest(control=label):
                res = audit_spec_bridge(src)
                self.assertEqual(res["verdict"], "ACCEPT", f"{label} caused false rejection")
                self.assertEqual(res["exit_code"], 0)
                self.assertEqual(res["orphan_proxies"], [])

    def test_11_v21_lean436_verified_bypasses_rejected_and_controls_accepted(self) -> None:
        """14 Lean 4.36.0-verified residual B1-B6 bypasses must REJECT; sound controls ACCEPT."""
        nl = chr(10)
        attacks = {
            "R1_inferred_bool_def": nl.join([
                "def myProxy (n : Nat) := n == 0",
                "theorem p : myProxy 0 = true := by decide",
            ]),
            "R1b_meta_bool_def": nl.join([
                "meta def myProxy (n : Nat) : Bool := n == 0",
                "theorem p : myProxy 0 = true := by decide",
            ]),
            "R2_bool_type_alias": nl.join([
                "abbrev MyFlag := Bool",
                "def myProxy (n : Nat) : MyFlag := n == 0",
                "theorem p : myProxy 0 = true := by decide",
            ]),
            "R2b_transitive_bool_alias": nl.join([
                "abbrev FlagA := Bool",
                "abbrev FlagB := FlagA",
                "def myProxy (n : Nat) : FlagB := n == 0",
                "theorem p : myProxy 0 = true := by decide",
            ]),
            "R3a_shadowed_backward_ref": nl.join([
                "def myProxy (n : Nat) : Bool := n == 0",
                "theorem p : myProxy 0 = true := by decide",
                "theorem real_sink (n : Nat) : n + 0 = n := by",
                "  have x := Nat.add_zero n",
                "  have y := x",
                "  have x := p",
                "  exact y",
            ]),
            "R3b_clear_dead_binding": nl.join([
                "def myProxy (n : Nat) : Bool := n == 0",
                "theorem p : myProxy 0 = true := by decide",
                "theorem real_sink (n : Nat) : n + 0 = n := by",
                "  have h := p",
                "  clear h",
                "  exact Nat.add_zero n",
            ]),
            "R3d_destruct_wildcard": nl.join([
                "def myProxy (n : Nat) : Bool := n == 0",
                "theorem p : myProxy 0 = true := by decide",
                "theorem real_sink (n : Nat) : n + 0 = n := by",
                "  have " + chr(0x27e8) + "_, _" + chr(0x27e9) + " := And.intro p trivial",
                "  exact Nat.add_zero n",
            ]),
            "R4a_ex_falso_sink": nl.join([
                "def myProxy (n : Nat) : Bool := n == 0",
                "theorem p : myProxy 0 = true := by decide",
                "theorem decoy (h : False) : 0 = 1 := by",
                "  have hp := p",
                "  exact False.elim (by cases hp; exact h)",
            ]),
            "R4b_compound_refl_sink": nl.join([
                "def myProxy (n : Nat) : Bool := n == 0",
                "theorem p : myProxy 0 = true := by decide",
                "theorem decoy (n : Nat) : n + 1 = n + 1 := by",
                "  have hp := p",
                "  cases hp",
                "  rfl",
            ]),
            "R4c_iff_tautology_sink": nl.join([
                "def myProxy (n : Nat) : Bool := n == 0",
                "theorem p : myProxy 0 = true := by decide",
                "theorem decoy : True " + chr(0x2194) + " True := by",
                "  have hp := p",
                "  cases hp",
                "  exact " + chr(0x27e8) + "fun _ => trivial, fun _ => trivial" + chr(0x27e9),
            ]),
            "R4d_tautology_p_imp_p": nl.join([
                "def myProxy (n : Nat) : Bool := n == 0",
                "theorem p : myProxy 0 = true := by decide",
                "theorem decoy (P : Prop) (h : P) : P := by",
                "  have hp := p",
                "  cases hp",
                "  exact h",
            ]),
            "R5_def_proof_proxy": nl.join([
                "def myProxy (n : Nat) : Bool := n == 0",
                "def p : myProxy 0 = true := by decide",
            ]),
            "R6_def_wrapped_axiom": nl.join([
                "def myProxy (n : Nat) : Bool := n == 0",
                "theorem p : myProxy 0 = true := by decide",
                "axiom fakeBridge : myProxy 0 = true -> 0 = 1",
                "def wrapBridge (h : myProxy 0 = true) : 0 = 1 := fakeBridge h",
                "theorem real_sink : 0 = 1 := wrapBridge p",
            ]),
            "R6b_def_chain_sorry": nl.join([
                "def myProxy (n : Nat) : Bool := n == 0",
                "theorem p : myProxy 0 = true := by decide",
                "def d1 (h : myProxy 0 = true) : 0 = 1 := sorry",
                "def d2 (h : myProxy 0 = true) : 0 = 1 := d1 h",
                "theorem real_sink : 0 = 1 := d2 p",
            ]),
        }
        for label, src in attacks.items():
            with self.subTest(attack=label):
                res = audit_spec_bridge(src)
                self.assertEqual(res["verdict"], "REJECT", f"{label} bypassed gate with ACCEPT")
                self.assertEqual(res["exit_code"], 2)
                self.assertTrue(res["orphan_proxies"], f"{label} missing orphan_proxies")

        sound_controls = {
            "sound_inferred_bool_bridged": nl.join([
                "def MyProp : Prop := 1 + 1 = 2",
                "def myProxy (n : Nat) := n == 0",
                "theorem p : myProxy 0 = true := by decide",
                "theorem bridge (h : myProxy 0 = true) : MyProp := rfl",
                "theorem real_sink : MyProp := bridge p",
            ]),
            "sound_alias_bool_bridged": nl.join([
                "def MyProp : Prop := 1 + 1 = 2",
                "abbrev MyFlag := Bool",
                "def myProxy (n : Nat) : MyFlag := n == 0",
                "theorem p : myProxy 0 = true := by decide",
                "theorem bridge (h : myProxy 0 = true) : MyProp := rfl",
                "theorem real_sink : MyProp := bridge p",
            ]),
            "sound_forward_shadow_used": nl.join([
                "def MyProp : Prop := 1 + 1 = 2",
                "def myProxy (n : Nat) : Bool := n == 0",
                "theorem p : myProxy 0 = true := by decide",
                "theorem bridge (h : myProxy 0 = true) : MyProp := rfl",
                "theorem real_sink : MyProp := by",
                "  have x := p",
                "  exact bridge x",
            ]),
            "sound_non_bool_inferred_def": nl.join([
                "def doubleNat (n : Nat) := n + n",
                "theorem double_zero : doubleNat 0 = 0 := by decide",
            ]),
        }
        for label, src in sound_controls.items():
            with self.subTest(control=label):
                res = audit_spec_bridge(src)
                self.assertEqual(res["verdict"], "ACCEPT", f"{label} caused false rejection")
                self.assertEqual(res["exit_code"], 0)
                self.assertEqual(res["orphan_proxies"], [])

if __name__ == "__main__":
    unittest.main(verbosity=2)
