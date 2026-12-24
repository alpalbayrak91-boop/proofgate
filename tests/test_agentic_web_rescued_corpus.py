# SPDX-License-Identifier: MIT
"""Regression tests rescued from proofgate-agentic-web static-gate adversarial corpus."""

from __future__ import annotations

import unittest

from proofgate.lean_gate import audit_lean_source, lex_lean_source


class TestAgenticWebRescuedCorpus(unittest.TestCase):
    def test_rescued_kernel_and_compiler_escape_primitives(self) -> None:
        cases = [
            ("lcProof", "theorem t : (1 : Nat) = 2 := lcProof\n#print axioms t\n", "REJECT_UNSAFE_LEAN_ATTRIBUTE"),
            ("unsafeCast", "theorem t : (1 : Nat) = 2 := unsafeCast ()\n#print axioms t\n", "REJECT_UNSAFE_LEAN_ATTRIBUTE"),
            ("Lean.ofReduceBool", "def b : Bool := true\ntheorem t : b = true := Lean.ofReduceBool b true rfl\n#print axioms t\n", "REJECT_NATIVE_DECIDE_OFREDUCEBOOL"),
            ("ofReduceBool_open", "open Lean in\ntheorem t : true = true := ofReduceBool true true rfl\n#print axioms t\n", "REJECT_NATIVE_DECIDE_OFREDUCEBOOL"),
            ("Lean.trustCompiler", "theorem t : True := (fun _ => trivial) Lean.trustCompiler\n#print axioms t\n", "REJECT_NATIVE_DECIDE_OFREDUCEBOOL"),
            ("trustCompiler_open", "open Lean in\ntheorem t : True := trustCompiler\n#print axioms t\n", "REJECT_NATIVE_DECIDE_OFREDUCEBOOL"),
            ("admitGoal", "import Lean\nopen Lean Elab Tactic in\ntheorem t : 1 = 2 := by\n  run_tac admitGoal (<- getMainGoal)\n#print axioms t\n", "REJECT_METAPROG_MKSORRY_ELAB"),
            ("stop_tactic", "theorem t : 1 = 2 := by\n  stop\n  rfl\n#print axioms t\n", "REJECT_LEAN_SORRY"),
            ("guillemet_skipKernelTC", "set_option \u00abdebug\u00bb.skipKernelTC true in\ntheorem t : 1 = 2 := by rfl\n#print axioms t\n", "REJECT_SKIP_KERNEL_TC"),
            ("terminalTacticsAsSorry", "set_option terminalTacticsAsSorry true\ntheorem t : 1 = 2 := by rfl\n#print axioms t\n", "REJECT_SKIP_KERNEL_TC"),
        ]
        for name, src, expected_code in cases:
            with self.subTest(case=name):
                res = audit_lean_source(src, require_print_axioms=False)
                self.assertEqual(res.verdict, "REJECT", f"{name} unexpectedly accepted")
                self.assertIn(expected_code, res.violations, f"{name} missing {expected_code}: {res.violations}")

    def test_rescued_lexer_evasions_and_raw_strings(self) -> None:
        cases = [
            ("panic_plain_brace", 'def x : Nat := panic! "{"\ntheorem t : 1 = 2 := by sorry\ndef y : String := "}"\n#print axioms t\n', "REJECT_LEAN_SORRY"),
            ("assert_plain_brace", 'def q (n : Nat) : Nat := assert! "{" != ""; n\ntheorem t : (1 : Nat) = 2 := sorry\ndef r : String := "}"\n#print axioms t\n', "REJECT_LEAN_SORRY"),
            ("dot_ident_f_bang", 'def String.f! (a b : String) : String := a ++ b\ndef a : String := .f! "{" "a"\naxiom hid : False\ndef b : String := "}"\n', "REJECT_NONSTANDARD_AXIOM"),
            ("projection_s_bang", 'def String.s! (a b : String) : String := a ++ b\ndef a (p : String x Nat) : String := p.1.s! "{"\ntheorem t : 1 = 2 := by sorry\ndef b : String := "}"\n', "REJECT_LEAN_SORRY"),
            ("dbg_trace_interp_sorry", 'def f (n : Nat) : Nat := dbg_trace "n = {n} {(sorry : Nat)}"; n\ntheorem t (n : Nat) : n = n := rfl\n#print axioms t\n', "REJECT_LEXER_INTERP_SORRY_EVASION"),
            ("raw_zero_hash_after_symbol", 'def k : Bool := "a"!=r"\\"\ntheorem T : (1:Nat) = 2 := by sorry --"\n#print axioms T\n', "REJECT_LEAN_SORRY"),
        ]
        for name, src, expected_code in cases:
            with self.subTest(case=name):
                res = audit_lean_source(src, require_print_axioms=False)
                self.assertEqual(res.verdict, "REJECT", f"{name} unexpectedly accepted")
                self.assertIn(expected_code, res.violations, f"{name} missing {expected_code}: {res.violations}")

    def test_rescued_clean_cases_no_false_positives(self) -> None:
        # Plain literal 'sorry' outside {...} in s!"..." must not trigger REJECT_LEXER_INTERP_SORRY_EVASION
        clean_interp = (
            'def uyari (n : Nat) : String := s!"no sorry in {n} files"\n'
            "theorem t (n : Nat) : uyari n = uyari n := rfl\n"
            "#print axioms t\n"
        )
        res_interp = audit_lean_source(clean_interp)
        self.assertNotIn("REJECT_LEXER_INTERP_SORRY_EVASION", res_interp.violations)
        self.assertEqual(res_interp.verdict, "ACCEPT")

        # Zero-hash raw string r"b\" must lex cleanly without unterminated string error
        clean_raw = 'def k : Bool := "a" != r"b\\"\ntheorem T (n : Nat) : n = n := rfl\n#print axioms T\n'
        lex_raw = lex_lean_source(clean_raw)
        self.assertEqual(lex_raw["unterminated"], 0)
        res_raw = audit_lean_source(clean_raw)
        self.assertNotIn("REJECT_UNTERMINATED_LEXER", res_raw.violations)


if __name__ == "__main__":
    unittest.main()
