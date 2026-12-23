# SPDX-License-Identifier: MIT
"""Zero-dependency stdlib unittest suite for ProofGate CLI check-lean-v3 subcommand."""
from __future__ import annotations

import io
import json
import pathlib
import tempfile
import unittest
from contextlib import redirect_stdout

from proofgate.cli import main


class TestCliCheckLeanV3Unittest(unittest.TestCase):
    def test_self_test_accept_and_zero_chr36(self) -> None:
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = main(["check-lean-v3", "--self-test"])
        out = buf.getvalue()
        self.assertEqual(rc, 0)
        self.assertNotIn(chr(36), out)
        parsed = json.loads(out)
        self.assertEqual(parsed["verdict"], "ACCEPT")
        self.assertEqual(parsed["primary_code"], "STATIC_ACCEPT_NOT_COMPILED")
        self.assertFalse(parsed["kernel_checked"])
        self.assertEqual(parsed["evidence_level"], "STATIC_ONLY")
        self.assertEqual(parsed["gate_bps"], 65400)

    def test_adversarial_demo_reject_d1_d6(self) -> None:
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = main(["check-lean-v3", "--adversarial-demo"])
        out = buf.getvalue()
        self.assertEqual(rc, 1)
        self.assertNotIn(chr(36), out)
        parsed = json.loads(out)
        self.assertEqual(parsed["verdict"], "REJECT")
        flags = parsed["d1_d6_flags"]
        self.assertTrue(flags["D2_guillemet_option"])
        self.assertTrue(flags["D3_section_variable_vacuity"])
        self.assertTrue(flags["D4_abbrev_alias_vacuity"])
        self.assertTrue(flags["D5_metaprog_escape"])
        self.assertTrue(flags["D6_g30_prefix_div_inv"])
        self.assertEqual(parsed["gate_bps"], -27200)

    def test_sarif_out_file_and_missing_file_fail_closed(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            sarif_path = pathlib.Path(tmpdir) / "v3_adv.sarif"
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = main([
                    "check-lean-v3",
                    "--adversarial-demo",
                    "--format",
                    "sarif",
                    "--sarif-out",
                    str(sarif_path),
                ])
            self.assertEqual(rc, 1)
            self.assertTrue(sarif_path.exists())
            sarif_text = sarif_path.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), sarif_text)
            sarif_obj = json.loads(sarif_text)
            self.assertEqual(sarif_obj["version"], "2.1.0")
            self.assertGreaterEqual(len(sarif_obj["runs"][0]["results"]), 5)

            missing_path = pathlib.Path(tmpdir) / "nonexistent_file.lean"
            buf_err = io.StringIO()
            with redirect_stdout(buf_err):
                rc_err = main(["check-lean-v3", str(missing_path)])
            self.assertEqual(rc_err, 1)
            err_obj = json.loads(buf_err.getvalue())
            self.assertEqual(err_obj["verdict"], "REJECT")
            self.assertEqual(err_obj["primary_code"], "REJECT_FILE_READ_ERROR")


if __name__ == "__main__":
    unittest.main()
