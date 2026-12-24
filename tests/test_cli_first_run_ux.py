# SPDX-License-Identifier: MIT
"""Regression tests for first-time-user CLI UX: --version, --self-test version, and check-kernel SKIPPED_NO_TOOLCHAIN warning."""
from __future__ import annotations

import contextlib
import io
import json
import pathlib
import tempfile
import unittest
from unittest import mock

import proofgate
from proofgate import cli
from proofgate.leanchecker_bridge import KernelReplayResult


class TestCliFirstRunUx(unittest.TestCase):
    def test_version_flag_matches_package_version(self) -> None:
        for flag in ("--version", "-V"):
            out = io.StringIO()
            err = io.StringIO()
            with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
                with self.assertRaises(SystemExit) as cm:
                    cli.main([flag])
            self.assertEqual(cm.exception.code, 0)
            self.assertEqual(out.getvalue().strip(), f"proofgate {proofgate.__version__}")

    def test_self_test_reports_package_version(self) -> None:
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            rc = cli.main(["--self-test"])
        self.assertEqual(rc, 0)
        payload = json.loads(out.getvalue())
        self.assertTrue(payload["all_pass"])
        self.assertEqual(payload["version"], proofgate.__version__)

    def test_check_kernel_receipt_out_warns_on_skipped_no_toolchain(self) -> None:
        skipped = KernelReplayResult(
            verdict="SKIPPED_NO_TOOLCHAIN",
            primary_code="SKIPPED_NO_TOOLCHAIN",
            violations=[],
            lean_rc=None,
            leanchecker_rc=None,
            fresh=False,
            toolchain=None,
            findings=[],
            stderr_excerpt="Lean 4 / leanchecker not installed; kernel replay skipped.",
        )
        with tempfile.TemporaryDirectory() as td:
            td_path = pathlib.Path(td)
            lean_file = td_path / "Proof.lean"
            lean_file.write_text("theorem demo : True := trivial\n", encoding="utf-8")
            rcpt_file = td_path / "Proof.receipt.json"
            out = io.StringIO()
            err = io.StringIO()
            with mock.patch.object(cli, "replay_lean_kernel", return_value=skipped):
                with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
                    rc = cli.main(["check-kernel", str(lean_file), "--receipt-out", str(rcpt_file)])
            self.assertEqual(rc, 0)
            self.assertTrue(rcpt_file.is_file())
            self.assertIn("SKIPPED_NO_TOOLCHAIN", err.getvalue())
            self.assertIn("--require-toolchain", err.getvalue())


if __name__ == "__main__":
    unittest.main()
