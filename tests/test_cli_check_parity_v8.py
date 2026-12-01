# SPDX-License-Identifier: MIT
"""Zero-dependency unittest CLI integration tests for ProofGate check-parity-v8 (DeclAxiomParity v8.0.0, D35-D40)."""

from __future__ import annotations

import contextlib
import io
import json
import pathlib
import subprocess
import sys
import tempfile
import unittest

from proofgate.cli import main, run_cli_self_test


class TestCliCheckParityV8(unittest.TestCase):
    def test_cli_self_test_includes_parity_v8(self) -> None:
        st = run_cli_self_test()
        self.assertTrue(st["all_pass"])
        self.assertTrue(st["checks"]["decl_axiom_parity_v8"])

    def test_cli_module_invocation_w_error_self_test(self) -> None:
        proc = subprocess.run(
            [sys.executable, "-W", "error", "-m", "proofgate.cli", "--self-test"],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stderr)
        payload = json.loads(proc.stdout)
        self.assertTrue(payload["all_pass"])
        self.assertTrue(payload["checks"]["decl_axiom_parity_v8"])

    def test_cli_check_parity_v8_accept_json_and_sarif(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_path = pathlib.Path(tmpdir)
            lean_file = tmp_path / "Clean.lean"
            lean_file.write_text("namespace C\ntheorem t1 : True := trivial\nend C\n", encoding="utf-8")
            ax_file = tmp_path / "axioms.txt"
            ax_file.write_text("'C.t1' does not depend on any axioms\n", encoding="utf-8")
            sarif_out = tmp_path / "out.sarif.json"

            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = main([
                    "check-parity-v8",
                    str(lean_file),
                    "--axioms-stdout",
                    str(ax_file),
                    "--expected-count",
                    "1",
                    "--sarif",
                    str(sarif_out),
                ])
            self.assertEqual(rc, 0)
            payload = json.loads(buf.getvalue())
            self.assertEqual(payload["verdict"], "ACCEPT")
            self.assertTrue(payload["passed"])
            self.assertEqual(payload["score_bps"], 20000)
            self.assertEqual(payload["coverage_bps"], 10000)
            self.assertEqual(payload["module_version"], "8.0.0")
            sarif_doc = json.loads(sarif_out.read_text(encoding="utf-8"))
            self.assertEqual(sarif_doc["version"], "2.1.0")
            self.assertEqual(sarif_doc["runs"][0]["tool"]["driver"]["version"], "8.0.0")

    def test_cli_check_parity_v8_rejects_d35_and_emits_sarif_and_junit(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_path = pathlib.Path(tmpdir)
            lean_file = tmp_path / "D35.lean"
            lean_file.write_text(
                'namespace D35\ndef s : String := r"\\"\ntheorem hidden_sorry : False := sorry\n-- "\ntheorem t_ok : True := trivial\nend D35\n',
                encoding="utf-8",
            )
            ax_file = tmp_path / "axioms.txt"
            ax_file.write_text("'D35.t_ok' does not depend on any axioms\n", encoding="utf-8")

            buf_s = io.StringIO()
            with contextlib.redirect_stdout(buf_s):
                rc = main([
                    "check-decl-axiom-parity-v8",
                    str(lean_file),
                    "--axioms-stdout",
                    str(ax_file),
                    "--expected-count",
                    "1",
                    "--format",
                    "sarif",
                ])
            self.assertEqual(rc, 1)
            sarif = json.loads(buf_s.getvalue())
            rule_ids = [r["ruleId"] for r in sarif["runs"][0]["results"]]
            self.assertIn("PG-PARITY-SRC-SORRY", rule_ids)

            buf_j = io.StringIO()
            with contextlib.redirect_stdout(buf_j):
                rc_j = main([
                    "decl-axiom-parity-v8",
                    str(lean_file),
                    "--axioms-stdout",
                    str(ax_file),
                    "--expected-count",
                    "1",
                    "--format",
                    "junit",
                ])
            self.assertEqual(rc_j, 1)
            xml_out = buf_j.getvalue()
            self.assertIn("ProofGate.DeclAxiomParityV8", xml_out)
            self.assertIn("PG-PARITY-SRC-SORRY", xml_out)

    def test_cli_check_parity_v8_d40_lenient_phantom_still_rejects_sorry(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_path = pathlib.Path(tmpdir)
            lean_file = tmp_path / "D40.lean"
            lean_file.write_text("namespace D40\ntheorem t40 : True := trivial\nend D40\n", encoding="utf-8")
            ax_file = tmp_path / "axioms.txt"
            ax_file.write_text(
                "'D40.t40' does not depend on any axioms\n'D40.helper_def' depends on axioms: [sorryAx]\n",
                encoding="utf-8",
            )
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = main([
                    "check-parity-v8",
                    str(lean_file),
                    "--axioms-stdout",
                    str(ax_file),
                    "--expected-count",
                    "1",
                    "--lenient-phantom-receipts",
                ])
            self.assertEqual(rc, 1)
            payload = json.loads(buf.getvalue())
            self.assertFalse(payload["passed"])
            self.assertEqual(payload["score_bps"], 1)

    def test_cli_check_parity_v8_d39_windows_and_uri_paths_accept(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_path = pathlib.Path(tmpdir)
            lean_file = tmp_path / "D39.lean"
            lean_file.write_text("namespace D39\ntheorem t39 : True := trivial\nend D39\n", encoding="utf-8")
            ax_file = tmp_path / "axioms.txt"
            ax_file.write_text("C:\\work\\Job.lean:4:0: info: 'D39.t39' does not depend on any axioms\n", encoding="utf-8")
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = main([
                    "check-parity-v8",
                    str(lean_file),
                    "--axioms-stdout",
                    str(ax_file),
                    "--expected-count",
                    "1",
                ])
            self.assertEqual(rc, 0)
            payload = json.loads(buf.getvalue())
            self.assertTrue(payload["passed"])
            self.assertEqual(payload["score_bps"], 20000)


if __name__ == "__main__":
    unittest.main()
