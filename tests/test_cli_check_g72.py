"""Unit tests for `proofgate check-g72` CLI subcommand (G72 SpecGuard + SARIF 2.1.0 + RFC 6962 receipt)."""
from __future__ import annotations

import io
import json
import pathlib
import subprocess
import sys
import tempfile
import unittest
from contextlib import redirect_stdout

from proofgate.cli import main

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


class TestCliCheckG72(unittest.TestCase):
    def test_cli_check_g72_clean_spec_and_test_subprocess(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            td_path = pathlib.Path(td)
            spec_p = td_path / "spec.txt"
            test_p = td_path / "test_sample.py"
            sarif_p = td_path / "out.sarif"
            spec_p.write_text("@ensures result >= 0\n", encoding="utf-8")
            test_p.write_text("assert clamp_pos(-5) == 0\nassert clamp_pos(3) == 3\n", encoding="utf-8")

            proc = subprocess.run(
                [
                    sys.executable,
                    "-m",
                    "proofgate",
                    "check-g72",
                    "--spec",
                    str(spec_p),
                    "--test",
                    str(test_p),
                    "--sarif-out",
                    str(sarif_p),
                ],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            out = json.loads(proc.stdout)
            self.assertEqual(out["verdict"], "ACCEPT")
            self.assertEqual(out["func_name"], "clamp_pos")
            self.assertFalse(out["is_conflicted"])
            self.assertEqual(len(out["rfc6962_merkle_root"]), 64)
            self.assertEqual(len(out["leaf_hashes"]), 4)

            self.assertTrue(sarif_p.is_file())
            sarif_bytes = sarif_p.read_bytes()
            self.assertEqual(sarif_bytes.count(36), 0)
            sarif = json.loads(sarif_bytes.decode("utf-8"))
            self.assertEqual(sarif["version"], "2.1.0")
            self.assertEqual(sarif["runs"][0]["results"], [])
            receipt = sarif["runs"][0]["properties"]["rfc6962_receipt"]
            self.assertEqual(receipt["merkle_root"], out["rfc6962_merkle_root"])
            self.assertEqual(receipt["leaf_hashes"], out["leaf_hashes"])
            self.assertEqual(receipt["tree_size"], 4)

    def test_cli_check_g72_conflict_reject_and_sarif_receipt(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            td_path = pathlib.Path(td)
            spec_p = td_path / "spec_conflict.txt"
            test_p = td_path / "test_conflict.py"
            sarif_p = td_path / "conflict.sarif"
            spec_p.write_text("@ensures result >= 10\n@ensures fee(2) == 20\n", encoding="utf-8")
            test_p.write_text("assert fee(1) == 5\n", encoding="utf-8")

            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = main([
                    "check-g72",
                    "--spec",
                    str(spec_p),
                    "--test",
                    str(test_p),
                    "--sarif-out",
                    str(sarif_p),
                ])
            self.assertEqual(rc, 1)
            out = json.loads(buf.getvalue())
            self.assertEqual(out["verdict"], "REJECT")
            self.assertTrue(out["is_conflicted"])
            self.assertEqual(out["func_name"], "fee")
            self.assertIn("PG-G72-TEST_OUTSIDE_INTENT_RANGE", out["violations"])
            self.assertEqual(len(out["rfc6962_merkle_root"]), 64)
            self.assertEqual(len(out["leaf_hashes"]), 4)

            sarif = json.loads(sarif_p.read_text(encoding="utf-8"))
            self.assertEqual(len(sarif["runs"][0]["results"]), 1)
            self.assertEqual(sarif["runs"][0]["results"][0]["ruleId"], "PG-G72-TEST_OUTSIDE_INTENT_RANGE")
            receipt = sarif["runs"][0]["properties"]["rfc6962_receipt"]
            self.assertEqual(receipt["merkle_root"], out["rfc6962_merkle_root"])
            self.assertEqual(receipt["tree_size"], 4)

    def test_cli_check_g72_self_test_and_missing_input(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            sarif_p = pathlib.Path(td) / "selftest.sarif"
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = main(["check-g72", "--self-test", "--sarif-out", str(sarif_p)])
            self.assertEqual(rc, 0)
            out = json.loads(buf.getvalue())
            self.assertEqual(out["verdict"], "ACCEPT")
            self.assertEqual(len(out["rfc6962_merkle_root"]), 64)
            self.assertTrue(sarif_p.is_file())

            buf_err = io.StringIO()
            with redirect_stdout(buf_err):
                rc_err = main(["check-g72"])
            self.assertEqual(rc_err, 1)
            err_out = json.loads(buf_err.getvalue())
            self.assertEqual(err_out["primary_code"], "REJECT_G72_MISSING_INPUT")


if __name__ == "__main__":
    unittest.main()
