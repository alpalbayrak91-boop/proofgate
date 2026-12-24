# SPDX-License-Identifier: MIT
import json
import pathlib
import subprocess
import sys
import tempfile
import unittest

import proofgate


def _run_cli(args):
    return subprocess.run(
        [sys.executable, "-m", "proofgate", *args],
        capture_output=True,
        text=True,
        check=False,
    )


class TestCliLeanSubstanceMcpFailClosed(unittest.TestCase):
    def test_check_lean_missing_file_returns_clean_reject_in_all_formats(self):
        with tempfile.TemporaryDirectory() as tmp:
            missing = str(pathlib.Path(tmp) / "no_such.lean")
            r_json = _run_cli(["check-lean", missing, "--strict", "--auto-implicit-false"])
            self.assertEqual(r_json.returncode, 1)
            self.assertNotIn("Traceback", r_json.stderr)
            d = json.loads(r_json.stdout)
            self.assertEqual(d["verdict"], "REJECT")
            self.assertEqual(d["primary_code"], "REJECT_FILE_READ_ERROR")

            r_sarif = _run_cli(["check-lean", missing, "--format", "sarif"])
            self.assertEqual(r_sarif.returncode, 1)
            self.assertNotIn("Traceback", r_sarif.stderr)
            sd = json.loads(r_sarif.stdout)
            self.assertEqual(sd["runs"][0]["tool"]["driver"]["semanticVersion"], proofgate.__version__)
            self.assertTrue(sd["runs"][0]["results"])

            r_junit = _run_cli(["check-lean", missing, "--format", "junit"])
            self.assertEqual(r_junit.returncode, 1)
            self.assertNotIn("Traceback", r_junit.stderr)
            self.assertIn("<failure", r_junit.stdout)

    def test_check_substance_missing_file_returns_clean_reject(self):
        with tempfile.TemporaryDirectory() as tmp:
            missing = str(pathlib.Path(tmp) / "no_such.lean")
            r = _run_cli(["check-substance", missing, "--strict-substance"])
            self.assertEqual(r.returncode, 1)
            self.assertNotIn("Traceback", r.stderr)
            d = json.loads(r.stdout)
            self.assertEqual(d["verdict"], "REJECT")
            self.assertEqual(d["primary_code"], "REJECT_FILE_READ_ERROR")

            r_sarif = _run_cli(["check-substance", missing, "--format", "sarif"])
            self.assertEqual(r_sarif.returncode, 1)
            self.assertNotIn("Traceback", r_sarif.stderr)
            self.assertTrue(json.loads(r_sarif.stdout)["runs"][0]["results"])

    def test_check_substance_out_of_range_min_bps_fails_closed(self):
        with tempfile.TemporaryDirectory() as tmp:
            good = pathlib.Path(tmp) / "good.lean"
            good.write_text("set_option autoImplicit false\ntheorem t : 1 + 1 = 2 := rfl\n", encoding="utf-8")
            for bad_bps in ("-1", "10001"):
                r = _run_cli(["check-substance", str(good), "--min-substance-bps", bad_bps])
                self.assertEqual(r.returncode, 1, bad_bps)
                self.assertNotIn("Traceback", r.stderr)
                d = json.loads(r.stdout)
                self.assertEqual(d["verdict"], "REJECT")
                self.assertEqual(d["primary_code"], "REJECT_INVALID_SUBSTANCE_THRESHOLD")

    def test_mcp_server_version_flag_matches_package_version(self):
        r = subprocess.run(
            [sys.executable, "-m", "proofgate.mcp_server", "--version"],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn(proofgate.__version__, r.stdout)


if __name__ == "__main__":
    unittest.main()
