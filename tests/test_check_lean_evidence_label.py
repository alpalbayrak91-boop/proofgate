# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Static Lean gates must not label a file as proved when Lean never checked it."""
from __future__ import annotations

import contextlib
import io
import json
import os
import stat
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from proofgate import __version__
from proofgate.cli import STATIC_ACCEPT_CODE, build_cli_parser, label_check_lean_evidence, main
from proofgate.lean_gate import check_lean_source
from proofgate.lean_v3_hardened_gate import check_lean_source_v3
from proofgate.mcp_server import proofgate_check_lean

FALSE_THEOREM = "theorem wrong (n : Nat) : n + 0 = n + 1 := by\n  rfl\n\n#print axioms wrong\n"


class TestCheckLeanEvidenceLabel(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self._tmp.cleanup)
        self.dir = Path(self._tmp.name)
        self.lean_file = self.dir / "Wrong.lean"
        self.lean_file.write_text(FALSE_THEOREM, encoding="utf-8")

    def _lean_stub(self, output: str, code: int) -> str:
        stub = self.dir / "lean"
        stub.write_text(f"#!/bin/sh\necho \"{output}\"\nexit {code}\n", encoding="utf-8")
        stub.chmod(stub.stat().st_mode | stat.S_IXUSR)
        return str(stub)

    def _run(self, *extra: str, cmd: str = "check-lean") -> tuple[int, dict, str]:
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = main([cmd, str(self.lean_file), *extra])
        return code, json.loads(out.getvalue()), err.getvalue()

    def test_static_pass_on_a_false_theorem_is_not_called_qed(self) -> None:
        code, payload, err = self._run()
        self.assertEqual((code, payload["verdict"]), (0, "ACCEPT"))
        self.assertEqual(payload["primary_code"], STATIC_ACCEPT_CODE)
        self.assertEqual((payload["evidence_level"], payload["kernel_checked"]), ("STATIC_ONLY", False))
        self.assertIn("Lean was not run", err)

    def test_compile_rejects_what_lean_rejects(self) -> None:
        code, payload, err = self._run("--compile", "--lean-bin", self._lean_stub("error: rfl failed", 1))
        self.assertEqual((code, payload["verdict"], payload["kernel_checked"]), (1, "REJECT", False))
        self.assertEqual(payload["primary_code"], "REJECT_LEAN_COMPILE")
        self.assertNotIn("static checks only", err)

    def test_compile_success_keeps_the_qed_code(self) -> None:
        ok = self._lean_stub("'wrong' does not depend on any axioms", 0)
        code, payload, err = self._run("--compile", "--lean-bin", ok)
        self.assertEqual((code, payload["primary_code"]), (0, "QED_ACCEPT"))
        self.assertEqual((payload["evidence_level"], payload["kernel_checked"]), ("COMPILED", True))
        self.assertEqual(err, "")

    def test_check_lean_v3_static_pass_is_not_called_qed(self) -> None:
        code, payload, err = self._run(cmd="check-lean-v3")
        self.assertEqual((code, payload["verdict"]), (0, "ACCEPT"))
        self.assertEqual(payload["primary_code"], STATIC_ACCEPT_CODE)
        self.assertEqual((payload["evidence_level"], payload["kernel_checked"]), ("STATIC_ONLY", False))
        self.assertIn("Lean was not run", err)

    def test_check_lean_v3_compile_rejects_false_theorem(self) -> None:
        code, payload, err = self._run(
            "--compile",
            "--lean-bin",
            self._lean_stub("error: rfl failed", 1),
            cmd="check-lean-v3",
        )
        self.assertEqual((code, payload["verdict"], payload["kernel_checked"]), (1, "REJECT", False))
        self.assertEqual(payload["primary_code"], "REJECT_LEAN_COMPILE")
        self.assertNotIn("static checks only", err)

    def test_check_lean_v3_compile_success_promotes_to_qed(self) -> None:
        ok = self._lean_stub("'wrong' does not depend on any axioms", 0)
        code, payload, err = self._run("--compile", "--lean-bin", ok, cmd="check-lean-v3")
        self.assertEqual((code, payload["verdict"], payload["primary_code"]), (0, "ACCEPT", "QED_ACCEPT"))
        self.assertEqual((payload["evidence_level"], payload["kernel_checked"]), ("COMPILED", True))
        self.assertEqual(err, "")

    def test_python_and_mcp_static_apis_return_static_accept_code(self) -> None:
        r1 = check_lean_source(FALSE_THEOREM)
        self.assertEqual(
            (r1.verdict, r1.primary_code, r1.kernel_checked, r1.evidence_level),
            ("ACCEPT", STATIC_ACCEPT_CODE, False, "STATIC_ONLY"),
        )
        self.assertEqual(r1.to_dict()["primary_code"], STATIC_ACCEPT_CODE)
        self.assertFalse(r1.to_dict()["kernel_checked"])

        r3 = check_lean_source_v3(FALSE_THEOREM)
        self.assertEqual(
            (r3.verdict, r3.primary_code, r3.kernel_checked, r3.evidence_level),
            ("ACCEPT", STATIC_ACCEPT_CODE, False, "STATIC_ONLY"),
        )
        self.assertEqual(r3.to_dict()["primary_code"], STATIC_ACCEPT_CODE)
        self.assertFalse(r3.to_dict()["kernel_checked"])

        mcp_res = proofgate_check_lean("set_option autoImplicit false\n" + FALSE_THEOREM)
        self.assertEqual((mcp_res["verdict"], mcp_res["primary_code"]), ("ACCEPT", STATIC_ACCEPT_CODE))
        self.assertEqual((mcp_res["kernel_checked"], mcp_res["evidence_level"]), (False, "STATIC_ONLY"))

    def test_verified_receipt_counts_and_unverified_does_not(self) -> None:
        bound = {
            "verdict": "ACCEPT",
            "primary_code": STATIC_ACCEPT_CODE,
            "evidence_level": "X",
            "receipt_binding": {"verified": True},
        }
        self.assertFalse(label_check_lean_evidence(bound))
        self.assertEqual(
            (bound["primary_code"], bound["evidence_level"], bound["kernel_checked"]),
            ("QED_ACCEPT", "X", True),
        )

        unbound = {"verdict": "ACCEPT", "primary_code": "QED_ACCEPT", "receipt_binding": {"verified": False}}
        self.assertTrue(label_check_lean_evidence(unbound))
        self.assertEqual((unbound["primary_code"], unbound["kernel_checked"]), (STATIC_ACCEPT_CODE, False))

        rejected = {
            "verdict": "REJECT",
            "primary_code": "REJECT_SORRY",
            "evidence_level": "STATIC_ONLY",
            "compiler_audit": {"verdict": "ACCEPT"},
        }
        self.assertFalse(label_check_lean_evidence(rejected))
        self.assertEqual(rejected["primary_code"], "REJECT_SORRY")

    def test_note_becomes_an_annotation_inside_github_actions(self) -> None:
        for cmd in ("check-lean", "check-lean-v3"):
            for flag, expected in (("true", True), ("", False)):
                with mock.patch.dict(os.environ, {"GITHUB_ACTIONS": flag}):
                    _, payload, err = self._run(cmd=cmd)
                self.assertEqual(err.startswith("::warning "), expected)
                self.assertEqual(payload["primary_code"], STATIC_ACCEPT_CODE)  # stdout stays valid JSON

    def test_cli_help_uses_package_version(self) -> None:
        help_text = build_cli_parser().format_help()
        self.assertIn(f"ProofGate v{__version__} Omni-Gate Verifier", help_text)
        self.assertNotIn("ProofGate v2.1.0", help_text)

        proc = subprocess.run(
            [sys.executable, "-W", "error", "-m", "proofgate.cli", "--help"],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn(f"ProofGate v{__version__} Omni-Gate Verifier", proc.stdout)
        self.assertEqual(proc.stderr, "")


if __name__ == "__main__":
    unittest.main()
