# SPDX-License-Identifier: MIT
"""COI=0 referee regression suite for E1..E6 kernel-replay lexer-desync & prefix bypasses."""
from __future__ import annotations

import os
import pathlib
import tempfile
import unittest

from proofgate.leanchecker_bridge import (
    LeanToolchain,
    audit_kernel_replay_axioms,
    discover_lean_toolchain,
    replay_lean_kernel,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


class TestKernelReplayLexerAndPrefixBypasses(unittest.TestCase):
    def _ensure_lean_or_skip(self) -> LeanToolchain:
        tc = discover_lean_toolchain()
        if tc is None:
            if os.environ.get("PROOFGATE_REQUIRE_LEAN_TESTS", "").strip() == "1":
                self.fail("Expected Lean 4 + leanchecker toolchain")
            self.skipTest("Lean 4 + leanchecker toolchain not installed")
        return tc

    def test_01_live_e1_open_in_axiom_and_primed_print_axioms_rejected(self) -> None:
        self._ensure_lean_or_skip()
        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td) / "E1OpenInPrimed.lean"
            p.write_text(
                "set_option autoImplicit false\n"
                "open Nat in axiom my_cheat : False\n"
                "theorem t' : False := my_cheat\n"
                "#print axioms t'\n",
                encoding="utf-8",
            )
            res = replay_lean_kernel(p, fresh=False, require_toolchain=True)
            self.assertEqual(res.verdict, "REJECT")
            self.assertIn("REJECT_CUSTOM_AXIOM", res.violations)
            self.assertIn("REJECT_CUSTOM_AXIOM_DECL", res.violations)

    def test_02_live_e2_attribute_prefixed_axiom_rejected(self) -> None:
        self._ensure_lean_or_skip()
        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td) / "E2SimpAxiom.lean"
            p.write_text(
                "set_option autoImplicit false\n"
                "@[simp] axiom zero_eq_one : 0 = 1\n"
                "theorem t_false : False := Nat.noConfusion zero_eq_one\n",
                encoding="utf-8",
            )
            res = replay_lean_kernel(p, fresh=False, require_toolchain=True)
            self.assertEqual(res.verdict, "REJECT")
            self.assertIn("REJECT_CUSTOM_AXIOM_DECL", res.violations)

    def test_03_live_e3_variable_in_axiom_rejected(self) -> None:
        self._ensure_lean_or_skip()
        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td) / "E3VarInAxiom.lean"
            p.write_text(
                "set_option autoImplicit false\n"
                "variable (n : Nat) in axiom my_cheat (h : n = n) : False\n"
                "theorem t_false : False := my_cheat 0 rfl\n",
                encoding="utf-8",
            )
            res = replay_lean_kernel(p, fresh=False, require_toolchain=True)
            self.assertEqual(res.verdict, "REJECT")
            self.assertIn("REJECT_CUSTOM_AXIOM_DECL", res.violations)

    def test_04_live_e4_char_dquote_lexer_desync_axiom_rejected(self) -> None:
        self._ensure_lean_or_skip()
        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td) / "E4CharDesync.lean"
            p.write_text(
                "set_option autoImplicit false\n"
                "def q1 : Char := '\"'\n"
                "axiom hidden_cheat : False\n"
                "theorem t_false : False := hidden_cheat\n"
                "def q2 : Char := '\"'\n",
                encoding="utf-8",
            )
            res = replay_lean_kernel(p, fresh=False, require_toolchain=True)
            self.assertEqual(res.verdict, "REJECT")
            self.assertIn("REJECT_CUSTOM_AXIOM_DECL", res.violations)

    def test_05_live_e5_guillemet_primed_axiom_rejected(self) -> None:
        self._ensure_lean_or_skip()
        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td) / "E5Guillemet.lean"
            p.write_text(
                "set_option autoImplicit false\n"
                "open Nat in axiom \u00abmy_cheat\u00bb : False\n"
                "theorem \u00abt'\u00bb : False := \u00abmy_cheat\u00bb\n"
                "#print axioms \u00abt'\u00bb\n",
                encoding="utf-8",
            )
            res = replay_lean_kernel(p, fresh=False, require_toolchain=True)
            self.assertEqual(res.verdict, "REJECT")
            self.assertIn("REJECT_CUSTOM_AXIOM", res.violations)
            self.assertIn("REJECT_CUSTOM_AXIOM_DECL", res.violations)

    def test_06_live_e6_silent_decide_plus_native_rejected(self) -> None:
        self._ensure_lean_or_skip()
        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td) / "E6DecideNative.lean"
            p.write_text(
                "set_option autoImplicit false\n"
                "theorem t_dn : 1 + 1 = 2 := by decide +native\n",
                encoding="utf-8",
            )
            res = replay_lean_kernel(p, fresh=False, require_toolchain=True)
            self.assertEqual(res.verdict, "REJECT")
            self.assertIn("REJECT_KERNEL_TRUST_AXIOM", res.violations)

    def test_07_unit_olean_native_aux_and_metaprog_and_unsafe_attr_rejected(self) -> None:
        v_olean, _, _ = audit_kernel_replay_axioms(
            "",
            "",
            source_text="theorem t : True := trivial\n",
            olean_bytes=b"olean\x00_native\x00decide\x00ax_1_1\x00",
        )
        self.assertIn("REJECT_KERNEL_TRUST_AXIOM", v_olean)

        v_mp, _, _ = audit_kernel_replay_axioms(
            "",
            "",
            source_text="#eval Lean.addDecl (Declaration.axiomDecl sorry)\n",
        )
        self.assertIn("REJECT_METAPROG_ADDDECL_AXIOM", v_mp)

        v_ua, _, _ = audit_kernel_replay_axioms(
            "",
            "",
            source_text="@[implemented_by fastImpl] def specFn (n : Nat) : Nat := n\n",
        )
        self.assertIn("REJECT_UNSAFE_LEAN_ATTRIBUTE", v_ua)

        v_dn_ax, _, _ = audit_kernel_replay_axioms(
            "'t_dn' depends on axioms: [t_dn._native.decide.ax_1_1]\n"
        )
        self.assertIn("REJECT_KERNEL_TRUST_AXIOM", v_dn_ax)

    def test_08_live_benign_char_dquote_guillemet_ident_and_formal_soundness_accepted(self) -> None:
        self._ensure_lean_or_skip()
        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td) / "BenignEdgeCases.lean"
            p.write_text(
                "set_option autoImplicit false\n"
                "def q1 : Char := '\"'\n"
                "def s_nat : String := \"_native\"\n"
                "def \u00abaxiom\u00bb : Nat := 42\n"
                "theorem clean' (n : Nat) : n + 0 = n := rfl\n"
                "#print axioms clean'\n",
                encoding="utf-8",
            )
            res = replay_lean_kernel(p, fresh=False, require_toolchain=True)
            self.assertEqual(res.verdict, "ACCEPT", res.stderr_excerpt)

        formal_path = REPO_ROOT / "formal" / "ProofGateKernelReplayLexerDesyncSoundness.lean"
        f_res = replay_lean_kernel(formal_path, fresh=False, require_toolchain=True)
        self.assertEqual(f_res.verdict, "ACCEPT", f_res.stderr_excerpt)
        self.assertIn("does not depend on any axioms", f_res.stdout_full)


if __name__ == "__main__":
    unittest.main()
