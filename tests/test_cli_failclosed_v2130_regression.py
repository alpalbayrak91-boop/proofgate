# SPDX-License-Identifier: MIT
from __future__ import annotations

import io
import json
import pathlib
import subprocess
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout

from proofgate import cli, sarif_export


class TestCliFailClosedV2130Regression(unittest.TestCase):
    def _run_cli(self, argv: list[str]) -> tuple[int, str, str]:
        out = io.StringIO()
        err = io.StringIO()
        with redirect_stdout(out), redirect_stderr(err):
            rc = cli.main(argv)
        return rc, out.getvalue(), err.getvalue()

    def test_olean_policy_sarif_rule_ids_registered(self) -> None:
        self.assertEqual(
            sarif_export.rule_id_for_violation("REJECT_TOTAL_TIMEOUT_EXCEEDED"),
            "PG-OLEAN-001",
        )
        self.assertEqual(
            sarif_export.rule_id_for_violation("REJECT_INVALID_TIMEOUT_BUDGET"),
            "PG-OLEAN-002",
        )
        self.assertEqual(
            sarif_export.rule_id_for_violation("REJECT_OLEAN_TARGET_OUTSIDE_ROOT"),
            "PG-OLEAN-003",
        )

    def test_olean_policy_target_outside_root_fails_closed_no_traceback(self) -> None:
        with tempfile.TemporaryDirectory() as d1, tempfile.TemporaryDirectory() as d2:
            target = pathlib.Path(d1) / "Demo.olean"
            target.write_bytes(b"dummy")
            rc, out, err = self._run_cli(
                [
                    "check-olean-policy",
                    str(target),
                    "--root",
                    d2,
                    "--no-compile",
                    "--format",
                    "json",
                ]
            )
            self.assertEqual(rc, 1)
            self.assertNotIn("Traceback", err)
            payload = json.loads(out)
            self.assertEqual(payload["verdict"], "REJECT")
            self.assertEqual(payload["primary_code"], "REJECT_OLEAN_TARGET_OUTSIDE_ROOT")

            rc_s, out_s, err_s = self._run_cli(
                [
                    "check-olean-policy",
                    str(target),
                    "--root",
                    d2,
                    "--no-compile",
                    "--format",
                    "sarif",
                ]
            )
            self.assertEqual(rc_s, 1)
            self.assertNotIn("Traceback", err_s)
            sarif_doc = json.loads(out_s)
            results = sarif_doc["runs"][0]["results"]
            self.assertTrue(len(results) >= 1)
            self.assertEqual(results[0]["ruleId"], "PG-OLEAN-003")

    def test_olean_policy_invalid_timeout_emits_pg_olean_002_in_sarif(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            target = pathlib.Path(d) / "Demo.olean"
            target.write_bytes(b"dummy")
            rc, out, err = self._run_cli(
                [
                    "check-olean-policy",
                    str(target),
                    "--no-compile",
                    "--total-timeout-sec",
                    "0",
                    "--format",
                    "sarif",
                ]
            )
            self.assertEqual(rc, 1)
            self.assertNotIn("Traceback", err)
            sarif_doc = json.loads(out)
            results = sarif_doc["runs"][0]["results"]
            self.assertTrue(len(results) >= 1)
            self.assertEqual(results[0]["ruleId"], "PG-OLEAN-002")

    def test_cli_subcommands_fail_closed_on_missing_and_non_utf8_files(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            tmp = pathlib.Path(d)
            missing = tmp / "does_not_exist.lean"
            bad_bin = tmp / "bad_utf8.lean"
            bad_bin.write_bytes(b"\xff\xfe\x00\x01")
            bad_json = tmp / "bad.json"
            bad_json.write_text("{not valid json", encoding="utf-8")
            ok_lean = tmp / "Ok.lean"
            ok_lean.write_text("theorem ok : True := trivial\n", encoding="utf-8")

            cases = [
                (["check-g61-dbm", str(missing)], 1),
                (["check-g61-dbm", str(bad_bin)], 1),
                (["check-spec-bridge", str(missing)], 1),
                (["check-spec-bridge", str(bad_bin)], 1),
                (["check-spec-bridge", str(ok_lean), "--axioms-json", str(bad_json)], 1),
                (["check-pg34-ci-v2", str(bad_bin)], 1),
                (["check-pg34-ci-v2", str(ok_lean), "--pins-json", str(bad_json)], 1),
                (["check-clique-unroll", str(missing)], 1),
                (["check-clique-unroll", str(bad_bin)], 1),
                (["check-g46-guardaware", str(missing)], 1),
                (["check-g46-guardaware", str(bad_json)], 1),
                (["check-parity-v8", str(missing)], 1),
                (["check-parity-v8", str(bad_bin)], 1),
                (["check-parity-v8", str(ok_lean), "--axioms-stdout", str(missing)], 1),
                (["check-compass-g31", str(missing)], 1),
                (["check-compass-g31", str(bad_bin)], 1),
                (["check-g78-v2", str(missing)], 1),
                (["check-g78-v2", str(bad_json)], 1),
                (["rse-pin", "--pin", str(missing)], 2),
                (["rse-pin", "--verify", str(bad_json), "--candidate", str(ok_lean)], 2),
                (["check-circularity", "--impl", str(missing), "--tests", str(missing)], 2),
            ]
            for argv, expected_rc in cases:
                with self.subTest(argv=argv):
                    rc, out, err = self._run_cli(argv)
                    self.assertEqual(rc, expected_rc)
                    self.assertNotIn("Traceback", out)
                    self.assertNotIn("Traceback", err)
                    parsed = json.loads(out)
                    self.assertIsInstance(parsed, dict)

    def test_broken_pipe_suppressed_cleanly(self) -> None:
        repo_root = pathlib.Path(__file__).resolve().parents[1]
        lean_file = repo_root / "formal" / "ProofGateTrajectoryDIFC.lean"
        p1 = subprocess.Popen(
            [sys.executable, "-m", "proofgate.cli", "check-lean", str(lean_file)],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            cwd=str(repo_root),
        )
        self.assertIsNotNone(p1.stdout)
        if p1.stdout is not None:
            _ = p1.stdout.read(32)
            p1.stdout.close()
        _, err_bytes = p1.communicate(timeout=15)
        err_txt = err_bytes.decode("utf-8", errors="replace")
        self.assertNotIn("BrokenPipeError", err_txt)
        self.assertNotIn("Traceback", err_txt)


if __name__ == "__main__":
    unittest.main()
