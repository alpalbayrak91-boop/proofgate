# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""`check-lean` must not label a file as proved when Lean never looked at it."""
from __future__ import annotations

import contextlib
import io
import json
import os
import stat
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from proofgate.cli import STATIC_ACCEPT_CODE, label_check_lean_evidence, main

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

    def _run(self, *extra: str) -> tuple[int, dict, str]:
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = main(["check-lean", str(self.lean_file), *extra])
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

    def test_verified_receipt_counts_and_unverified_does_not(self) -> None:
        bound = {"verdict": "ACCEPT", "primary_code": "QED_ACCEPT", "evidence_level": "X", "receipt_binding": {"verified": True}}
        self.assertFalse(label_check_lean_evidence(bound))
        self.assertEqual((bound["primary_code"], bound["evidence_level"]), ("QED_ACCEPT", "X"))
        unbound = {"verdict": "ACCEPT", "primary_code": "QED_ACCEPT", "receipt_binding": {"verified": False}}
        self.assertTrue(label_check_lean_evidence(unbound))
        self.assertEqual(unbound["primary_code"], STATIC_ACCEPT_CODE)

    def test_note_becomes_an_annotation_inside_github_actions(self) -> None:
        for flag, expected in (("true", True), ("", False)):
            with mock.patch.dict(os.environ, {"GITHUB_ACTIONS": flag}):
                _, payload, err = self._run()
            self.assertEqual(err.startswith("::warning "), expected)
            self.assertEqual(payload["primary_code"], STATIC_ACCEPT_CODE)  # stdout stays valid JSON


if __name__ == "__main__":
    unittest.main()
