# SPDX-License-Identifier: MIT
"""Regression tests unifying check-g77 --v2 --v2-comparative-audit with g77_engine_v2 JSON/SARIF/JUnit schema."""
from __future__ import annotations

import json
import subprocess
import sys
import unittest


def _run_cli(argv: list[str]) -> tuple[int, str, str]:
    proc = subprocess.run(
        [sys.executable, "-m", "proofgate.cli"] + argv,
        capture_output=True,
        text=True,
    )
    return proc.returncode, proc.stdout, proc.stderr


class TestG77CliV2ComparativeAuditSchemaUnification(unittest.TestCase):
    def test_v2_comparative_audit_matches_g77_engine_v2_schema_and_values(self) -> None:
        rc_ref, out_ref, _ = _run_cli(
            ["check-g77-v2", "--comparative-audit", "--pbt-trials", "50", "--format", "json"]
        )
        self.assertEqual(rc_ref, 0)
        ref_doc = json.loads(out_ref)

        for argv in (
            ["check-g77", "--v2", "--v2-comparative-audit", "--pbt-trials", "50", "--format", "json"],
            ["check-g77", "--v2-comparative-audit", "--pbt-trials", "50", "--format", "json"],
        ):
            with self.subTest(argv=argv):
                rc, out, _ = _run_cli(argv)
                self.assertEqual(rc, 0)
                doc = json.loads(out)
                self.assertEqual(sorted(doc.keys()), sorted(ref_doc.keys()))
                self.assertEqual(doc.get("engine"), ref_doc.get("engine"))
                self.assertEqual(doc.get("primary_code"), ref_doc.get("primary_code"))
                self.assertEqual(doc.get("gate_bps"), ref_doc.get("gate_bps"))
                self.assertEqual(doc.get("pbt_trials"), ref_doc.get("pbt_trials"))
                self.assertEqual(doc.get("pbt_failures"), 0)

    def test_v2_comparative_audit_conflicts_with_engine_v077_fail_closed(self) -> None:
        rc, out, _ = _run_cli(
            ["check-g77", "--v2-comparative-audit", "--engine", "v077", "--format", "json"]
        )
        self.assertEqual(rc, 1)
        doc = json.loads(out)
        self.assertEqual(doc.get("verdict"), "REJECT")
        self.assertEqual(doc.get("primary_code"), "REJECT_G77_CONFLICTING_ENGINE_FLAGS")

    def test_v2_comparative_audit_sarif_and_junit_parity(self) -> None:
        rc_sarif, out_sarif, _ = _run_cli(
            ["check-g77", "--v2", "--v2-comparative-audit", "--pbt-trials", "50", "--format", "sarif"]
        )
        self.assertEqual(rc_sarif, 0)
        sarif_doc = json.loads(out_sarif)
        self.assertEqual(sarif_doc.get("version"), "2.1.0")

        rc_junit, out_junit, _ = _run_cli(
            ["check-g77", "--v2", "--v2-comparative-audit", "--pbt-trials", "50", "--format", "junit"]
        )
        self.assertEqual(rc_junit, 0)
        self.assertIn("<testsuite", out_junit)


if __name__ == "__main__":
    unittest.main()
