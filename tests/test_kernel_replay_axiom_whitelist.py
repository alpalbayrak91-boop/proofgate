# SPDX-License-Identifier: MIT
"""Verifier-First regression suite for IS-BLG-2300EB41 kernel-replay sorryAx & axiom whitelist."""
from __future__ import annotations

import contextlib
import io
import json
import os
import pathlib
import tempfile
import unittest
from unittest import mock

from proofgate.cli import main as cli_main
from proofgate.leanchecker_bridge import (
    ALLOWED_STANDARD_AXIOMS,
    LeanToolchain,
    audit_kernel_replay_axioms,
    replay_lean_kernel,
    discover_lean_toolchain,
)


class TestKernelReplayAxiomWhitelist(unittest.TestCase):
    def _ensure_lean_or_skip(self) -> LeanToolchain:
        tc = discover_lean_toolchain()
        if tc is None:
            if os.environ.get("PROOFGATE_REQUIRE_LEAN_TESTS", "").strip() == "1":
                self.fail("Expected Lean 4 + leanchecker toolchain")
            self.skipTest("Lean 4 + leanchecker toolchain not installed")
        return tc

    def test_01_allowed_whitelist_is_exact_three_standard_axioms(self) -> None:
        self.assertEqual(
            ALLOWED_STANDARD_AXIOMS,
            frozenset({"propext", "Classical.choice", "Quot.sound"}),
        )

    def test_02_parser_accepts_zero_and_multiline_standard_axioms(self) -> None:
        viols, findings, rejected = audit_kernel_replay_axioms(
            "'t_zero' does not depend on any axioms\n"
            "'t_std' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
        )
        self.assertEqual(viols, [])
        self.assertEqual(findings, [])
        self.assertEqual(rejected, [])

    def test_03_parser_rejects_sorryax_trust_and_custom_axioms(self) -> None:
        v1, _, r1 = audit_kernel_replay_axioms("'t1' depends on axioms: [sorryAx]\n")
        self.assertIn("REJECT_SORRYAX", v1)
        self.assertIn("sorryAx", r1)

        v2, _, r2 = audit_kernel_replay_axioms(
            "'t2' depends on axioms: [propext, Lean.ofReduceBool, Lean.trustCompiler]\n"
        )
        self.assertIn("REJECT_KERNEL_TRUST_AXIOM", v2)
        self.assertIn("Lean.ofReduceBool", r2)
        self.assertIn("Lean.trustCompiler", r2)

        v3, _, r3 = audit_kernel_replay_axioms("'t3' depends on axioms: [my_cheat]\n")
        self.assertIn("REJECT_CUSTOM_AXIOM", v3)
        self.assertIn("my_cheat", r3)

        v4, _, r4 = audit_kernel_replay_axioms(
            "'t_nd' depends on axioms: [t_nd._native.native_decide.ax_1_1]\n"
        )
        self.assertIn("REJECT_KERNEL_TRUST_AXIOM", v4)
        self.assertIn("t_nd._native.native_decide.ax_1_1", r4)

    def test_04_parser_rejects_compiler_sorry_warning_even_without_print_axioms(self) -> None:
        v, _, r = audit_kernel_replay_axioms(
            "/tmp/PgTarget.lean:3:8: warning: declaration uses `sorry`\n"
        )
        self.assertIn("REJECT_SORRYAX", v)
        self.assertIn("sorryAx", r)

    def test_05_live_bypass_a_custom_axiom_rejected(self) -> None:
        self._ensure_lean_or_skip()
        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td) / "BypassA.lean"
            p.write_text(
                "set_option autoImplicit false\n"
                "axiom my_cheat : False\n"
                "theorem t_cheat : False := my_cheat\n"
                "#print axioms t_cheat\n",
                encoding="utf-8",
            )
            res = replay_lean_kernel(p, fresh=False, require_toolchain=True)
            self.assertEqual(res.verdict, "REJECT")
            self.assertIn("REJECT_CUSTOM_AXIOM", res.violations)

    def test_06_live_bypass_b_native_decide_rejected(self) -> None:
        self._ensure_lean_or_skip()
        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td) / "BypassB.lean"
            p.write_text(
                "set_option autoImplicit false\n"
                "theorem t_nd : 1 + 1 = 2 := by native_decide\n"
                "#print axioms t_nd\n",
                encoding="utf-8",
            )
            res = replay_lean_kernel(p, fresh=False, require_toolchain=True)
            self.assertEqual(res.verdict, "REJECT")
            self.assertIn("REJECT_KERNEL_TRUST_AXIOM", res.violations)

    def test_07_live_bypass_c_warning_as_error_false_sorry_rejected(self) -> None:
        self._ensure_lean_or_skip()
        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td) / "BypassC.lean"
            p.write_text(
                "set_option autoImplicit false\n"
                "set_option warningAsError false\n"
                "theorem t_sorry : False := sorry\n"
                "#print axioms t_sorry\n",
                encoding="utf-8",
            )
            res = replay_lean_kernel(p, fresh=False, require_toolchain=True)
            self.assertEqual(res.verdict, "REJECT")
            self.assertIn("REJECT_SORRYAX", res.violations)

    def test_08_live_bypass_d_silent_axiom_without_print_axioms_rejected(self) -> None:
        self._ensure_lean_or_skip()
        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td) / "BypassD.lean"
            p.write_text(
                "set_option autoImplicit false\n"
                "axiom silent_cheat : False\n"
                "theorem t_silent : False := silent_cheat\n",
                encoding="utf-8",
            )
            res = replay_lean_kernel(p, fresh=False, require_toolchain=True)
            self.assertEqual(res.verdict, "REJECT")
            self.assertIn("REJECT_CUSTOM_AXIOM_DECL", res.violations)

    def test_09_live_benign_comment_and_string_mentioning_sorry_and_axiom_accepted(self) -> None:
        self._ensure_lean_or_skip()
        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td) / "Benign.lean"
            p.write_text(
                "set_option autoImplicit false\n"
                "-- does not use sorry or axiom or native_decide\n"
                "/- nested /- sorryAx -/ comment -/\n"
                'def note : String := "no sorry or axiom here"\n'
                "theorem t_clean (n : Nat) : n + 0 = n := rfl\n"
                "#print axioms t_clean\n",
                encoding="utf-8",
            )
            res = replay_lean_kernel(p, fresh=False, require_toolchain=True)
            self.assertEqual(res.verdict, "ACCEPT", res.stderr_excerpt)

    def test_10_cli_sarif_emits_rule_for_custom_axiom_bypass(self) -> None:
        fake_tc = LeanToolchain("lean", "leanchecker", "/tmp", "fake")
        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td) / "FakeAxiom.lean"
            p.write_text(
                "axiom cheat : False\ntheorem t : False := cheat\n#print axioms t\n",
                encoding="utf-8",
            )

            def fake_run(cmd, **kwargs):
                if pathlib.Path(cmd[0]).name == "lean":
                    out_idx = cmd.index("-o") + 1
                    pathlib.Path(cmd[out_idx]).write_bytes(b"FAKE_OLEAN")
                    return mock.Mock(
                        returncode=0,
                        stdout="'t' depends on axioms: [cheat]\n",
                        stderr="",
                    )
                return mock.Mock(returncode=0, stdout="", stderr="")

            with mock.patch("proofgate.leanchecker_bridge.discover_lean_toolchain", return_value=fake_tc):
                with mock.patch("proofgate.leanchecker_bridge.subprocess.run", side_effect=fake_run):
                    buf = io.StringIO()
                    with contextlib.redirect_stdout(buf):
                        rc = cli_main(["check-kernel", str(p), "--format", "sarif"])
            self.assertEqual(rc, 1)
            sarif = json.loads(buf.getvalue())
            rules = [r["ruleId"] for r in sarif["runs"][0]["results"]]
            self.assertTrue(any(r.startswith("PG-LEAN-") for r in rules), rules)


if __name__ == "__main__":
    unittest.main()
