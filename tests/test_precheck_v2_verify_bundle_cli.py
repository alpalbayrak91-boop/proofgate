# SPDX-License-Identifier: MIT
"""Regression tests for check-preproof --verify-bundle CLI & precheck_v2 OASIS SARIF 2.1.0 parity."""

from __future__ import annotations

import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path

from proofgate import cli
from proofgate import precheck_v2 as pv2


class TestPrecheckV2VerifyBundleCLI(unittest.TestCase):
    def _run_cli(self, argv: list[str]) -> tuple[int, str]:
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = cli.main(argv)
        return rc, buf.getvalue()

    def test_valid_no_counterexample_bundle_default_and_kural3_sarif(self) -> None:
        r11 = pv2.run_erdos11_small_odd_check(n_max=51)
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            bundle = td_p / "bundle_ok.json"
            bundle.write_text(json.dumps({"receipts": [r11.to_dict()]}, indent=2), encoding="utf-8")
            s_def = td_p / "def.sarif.json"
            s_k3 = td_p / "k3.sarif.json"

            rc_def, out_def = self._run_cli(["check-preproof", "--verify-bundle", str(bundle), "--sarif-out", str(s_def)])
            self.assertEqual(rc_def, 0)
            p_def = json.loads(out_def)
            self.assertTrue(p_def["bundle_verification"]["bundle_ok"])
            self.assertTrue(p_def["sarif_roundtrip_ok"])
            self.assertTrue(s_def.exists())
            doc_def = json.loads(s_def.read_text(encoding="utf-8"))
            self.assertEqual(doc_def["version"], "2.1.0")
            self.assertIn(chr(36) + "schema", doc_def)
            self.assertNotIn("sarif_schema_uri", doc_def)

            rc_k3, out_k3 = self._run_cli([
                "check-preproof", "--verify-bundle", str(bundle),
                "--kural3-zero-chr36", "--sarif-out", str(s_k3),
            ])
            self.assertEqual(rc_k3, 0)
            p_k3 = json.loads(out_k3)
            self.assertTrue(p_k3["bundle_verification"]["bundle_ok"])
            self.assertTrue(p_k3["sarif_roundtrip_ok"])
            self.assertTrue(s_k3.exists())
            raw_k3 = s_k3.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), raw_k3)
            doc_k3 = json.loads(raw_k3)
            self.assertEqual(doc_k3["version"], "2.1.0")
            self.assertNotIn("sarif_schema_uri", doc_k3)
            self.assertNotIn(chr(36) + "schema", doc_k3)

    def test_valid_counterexample_bundle_returns_rc1_and_writes_sarif(self) -> None:
        r11 = pv2.run_erdos11_small_odd_check(n_max=51)
        r787 = pv2.run_erdos787_a13_sym_check()
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            bundle = td_p / "bundle_ce.json"
            bundle.write_text(json.dumps({"receipts": [r11.to_dict(), r787.to_dict()]}, indent=2), encoding="utf-8")
            s_k3 = td_p / "ce_k3.sarif.json"

            rc, out = self._run_cli([
                "check-preproof", "--verify-bundle", str(bundle),
                "--kural3-zero-chr36", "--sarif-out", str(s_k3),
            ])
            self.assertEqual(rc, 1)
            payload = json.loads(out)
            self.assertTrue(payload["bundle_verification"]["bundle_ok"])
            self.assertTrue(payload["sarif_roundtrip_ok"])
            self.assertTrue(s_k3.exists())
            raw = s_k3.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), raw)
            self.assertNotIn("sarif_schema_uri", json.loads(raw))

    def test_tampered_bundle_fails_closed_rc2_without_writing_sarif(self) -> None:
        r11 = pv2.run_erdos11_small_odd_check(n_max=51).to_dict()
        r11["stdout_sha256"] = "0" * 64
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            bundle = td_p / "tampered.json"
            bundle.write_text(json.dumps({"receipts": [r11]}, indent=2), encoding="utf-8")
            sarif_out = td_p / "should_not_exist.sarif.json"

            rc, out = self._run_cli(["check-preproof", "--verify-bundle", str(bundle), "--sarif-out", str(sarif_out)])
            self.assertEqual(rc, 2)
            payload = json.loads(out)
            self.assertFalse(payload["bundle_verification"]["bundle_ok"])
            self.assertEqual(payload["bundle_verification"]["reason"], "RECEIPT_VERIFICATION_REJECTED")
            self.assertFalse(sarif_out.exists())

    def test_verify_sarif_roundtrip_rejects_injected_sarif_schema_uri_under_kural3(self) -> None:
        r11 = pv2.run_erdos11_small_odd_check(n_max=51)
        doc = pv2.to_sarif_210_v2([r11], kural3_zero_chr36=True)
        self.assertNotIn("sarif_schema_uri", doc)
        doc["sarif_schema_uri"] = "https://json.schemastore.org/sarif-2.1.0.json"
        ok, errs = pv2.verify_sarif_roundtrip(doc, [r11], kural3_zero_chr36=True)
        self.assertFalse(ok)
        self.assertIn("KURAL3_FORBIDDEN_SARIF_SCHEMA_URI", errs)


if __name__ == "__main__":
    unittest.main()
