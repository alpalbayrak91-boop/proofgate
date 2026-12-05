# SPDX-License-Identifier: MIT
"""COI=0 adversarial regression suite for compiled .olean environment axiom audit."""
from __future__ import annotations

import pathlib
import subprocess
import tempfile
import unittest
from unittest import mock

from proofgate.leanchecker_bridge import (
    LeanToolchain,
    _strip_lean_comments_and_strings,
    audit_kernel_replay_axioms,
    audit_olean_environment_axioms,
    discover_lean_toolchain,
    replay_lean_kernel,
)
from proofgate.sarif_export import _RULE_CATALOG


class TestOleanEnvAxiomAuditUnit(unittest.TestCase):
    def test_strip_char_literal_double_quote_does_not_swallow_code(self) -> None:
        q = chr(34); src = f"def q : Char := '{q}'\naxiom my_cheat : False\n"
        stripped = _strip_lean_comments_and_strings(src)
        self.assertIn("axiom my_cheat", stripped)

    def test_strip_escaped_single_quote_char_literal(self) -> None:
        src = "def sq : Char := '\\''\naxiom my_cheat : False\n"
        stripped = _strip_lean_comments_and_strings(src)
        self.assertIn("axiom my_cheat", stripped)

    def test_static_audit_catches_attr_axiom_and_pipe_sorryax(self) -> None:
        v1, _, _ = audit_kernel_replay_axioms(
            "",
            source_text="@[simp] axiom my_cheat : False\ntheorem evil : False := my_cheat\n",
        )
        self.assertIn("REJECT_CUSTOM_AXIOM_DECL", v1)

        v2, _, _ = audit_kernel_replay_axioms(
            "",
            source_text="theorem evil : Nat -> False\n| _ => sorryAx False false\n",
        )
        self.assertIn("REJECT_SORRYAX", v2)

    def test_sarif_rule_for_audit_error(self) -> None:
        rule = _RULE_CATALOG["REJECT_AXIOM_AUDIT_ERROR"]
        self.assertEqual(rule[0], "PG-LEAN-008")

    def test_olean_audit_fail_closed_when_ok_sentinel_missing(self) -> None:
        tc = LeanToolchain(
            lean_bin="/usr/bin/true",
            leanchecker_bin="/usr/bin/true",
            stdlib_dir="/tmp",
            toolchain_name="mock-v4.36.0",
        )
        fake_proc = subprocess.CompletedProcess(
            args=["lean"], returncode=0, stdout="", stderr=""
        )
        with tempfile.TemporaryDirectory() as td:
            with (
                mock.patch(
                    "proofgate.leanchecker_bridge._ensure_olean_audit_lib",
                    return_value=(pathlib.Path(td), None),
                ),
                mock.patch(
                    "proofgate.leanchecker_bridge.subprocess.run",
                    return_value=fake_proc,
                ),
            ):
                viols, findings, _ = audit_olean_environment_axioms(
                    tc, td, "PgTarget", {}
                )
        self.assertEqual(viols, ["REJECT_AXIOM_AUDIT_ERROR"])
        self.assertTrue(findings)


@unittest.skipIf(
    discover_lean_toolchain() is None,
    "Lean 4 + leanchecker toolchain not installed",
)
class TestOleanEnvAxiomAuditLive(unittest.TestCase):
    def _run_case(self, lean_src: str):
        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td) / "Target.lean"
            p.write_text(lean_src, encoding="utf-8")
            return replay_lean_kernel(
                str(p),
                fresh=False,
                require_toolchain=True,
                prescan_mode="off",
                static_prescan_mode="off",
                enforce_axiom_whitelist=True,
            )

    def test_ce1_attr_prefixed_axiom_rejected(self) -> None:
        res = self._run_case(
            "@[simp] axiom my_cheat : False\ntheorem evil1 : False := my_cheat\n"
        )
        self.assertEqual(res.verdict, "REJECT")
        self.assertIn("REJECT_CUSTOM_AXIOM", res.primary_code)

    def test_ce2_char_quote_swallow_axiom_rejected(self) -> None:
        q = chr(34)
        res = self._run_case(
            f"def q : Char := '{q}'\naxiom my_cheat : False\ntheorem evil2 : False := my_cheat\n"
        )
        self.assertEqual(res.verdict, "REJECT")
        self.assertIn("REJECT_CUSTOM_AXIOM", res.primary_code)

    def test_ce3_pipe_sorryax_nowarn_rejected(self) -> None:
        res = self._run_case(
            "set_option warn.sorry false\ntheorem evil3 : Nat -> False\n| _ => sorryAx False false\n"
        )
        self.assertEqual(res.verdict, "REJECT")
        self.assertEqual(res.primary_code, "REJECT_SORRYAX")

    def test_ce5_char_quote_sorry_nowarn_rejected(self) -> None:
        q = chr(34)
        res = self._run_case(
            f"def q : Char := '{q}'\nset_option warn.sorry false\ntheorem evil5 : False := by sorry\n"
        )
        self.assertEqual(res.verdict, "REJECT")
        self.assertEqual(res.primary_code, "REJECT_SORRYAX")

    def test_ce6_macro_synthesized_axiom_rejected(self) -> None:
        d = chr(36)
        src = (
            'syntax "my_magic" ident : command\n'
            f"macro_rules | `(my_magic {d}x) => `(axiom {d}x : False)\n"
            "my_magic secret_ax\n"
            "theorem evil6 : False := secret_ax\n"
        )
        res = self._run_case(src)
        self.assertEqual(res.verdict, "REJECT")
        self.assertIn("REJECT_CUSTOM_AXIOM", res.primary_code)

    def test_ce7_char_quote_native_decide_rejected(self) -> None:
        q = chr(34)
        res = self._run_case(
            f"def q : Char := '{q}'\ntheorem evil7 : 1 + 1 = 2 := by native_decide\n"
        )
        self.assertEqual(res.verdict, "REJECT")
        self.assertEqual(res.primary_code, "REJECT_KERNEL_TRUST_AXIOM")

    def test_clean_char_quote_and_soundness_file_accepted(self) -> None:
        q = chr(34)
        res = self._run_case(
            f"def q : Char := '{q}'\ntheorem ok_thm (p : Prop) : p -> p := fun h => h\n"
        )
        self.assertEqual(res.verdict, "ACCEPT")
        self.assertEqual(res.primary_code, "KERNEL_REPLAY_ACCEPT")

        formal_path = (
            pathlib.Path(__file__).resolve().parents[1]
            / "formal"
            / "ProofGateOleanEnvAxiomAuditSoundness.lean"
        )
        res_formal = replay_lean_kernel(
            str(formal_path),
            fresh=False,
            require_toolchain=True,
            enforce_axiom_whitelist=True,
        )
        self.assertEqual(res_formal.verdict, "ACCEPT")
        self.assertEqual(res_formal.primary_code, "KERNEL_REPLAY_ACCEPT")


if __name__ == "__main__":
    unittest.main()
