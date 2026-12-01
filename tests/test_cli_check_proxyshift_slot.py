# SPDX-License-Identifier: MIT
"""CLI, SARIF v2.1.0, Pure-AST & Workflow CI tests for check-proxyshift-slot."""
from __future__ import annotations

import contextlib
import io
import json
import pathlib
import tempfile
import unittest

from proofgate.cli import main as cli_main
from proofgate.proxyshift_slot_gate import (
    build_proxyshift_slot_selftest_bundle,
    proxyshift_slot_gate_bps,
    run_experiment_4_pbt_and_adversarial_gate,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


class TestCliCheckProxyShiftSlot(unittest.TestCase):
    def _run_cli(self, argv: list[str]) -> tuple[int, str]:
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = cli_main(argv)
        return rc, buf.getvalue()

    def test_self_test_accept_and_sarif_zero_chr36(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            sarif_p = pathlib.Path(td) / "proxyshift.sarif"
            rc, out = self._run_cli(["check-proxyshift-slot", "--self-test", "--sarif-out", str(sarif_p)])
            self.assertEqual(rc, 0)
            self.assertNotIn(chr(36), out)
            data = json.loads(out)
            self.assertEqual(data["verdict"], "ACCEPT")
            self.assertTrue(data["adversarial_demo_rejected"])
            self.assertTrue(data["co_names_empty"])
            self.assertEqual(len(data["rfc6962_merkle_root"]), 64)
            raw_sarif = sarif_p.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), raw_sarif)
            sdoc = json.loads(raw_sarif)
            self.assertEqual(sdoc["version"], "2.1.0")
            self.assertEqual(sdoc["runs"][0]["properties"]["verdict"], "ACCEPT")

    def test_adversarial_demo_reject_with_pg_proxyshift_001(self) -> None:
        rc, out = self._run_cli(["check-proxyshift-slot", "--adversarial-demo", "--format", "sarif"])
        self.assertEqual(rc, 1)
        self.assertNotIn(chr(36), out)
        sdoc = json.loads(out)
        self.assertEqual(sdoc["version"], "2.1.0")
        rule_ids = {r["ruleId"] for r in sdoc["runs"][0]["results"]}
        self.assertIn("PG-PROXYSHIFT-001", rule_ids)

    def test_bundle_json_and_malformed_fail_closed(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            good_p = pathlib.Path(td) / "good.json"
            good_p.write_text(json.dumps(build_proxyshift_slot_selftest_bundle()), encoding="utf-8")
            rc, out = self._run_cli(["check-proxyshift-slot", str(good_p)])
            self.assertEqual(rc, 0)
            self.assertEqual(json.loads(out)["verdict"], "ACCEPT")

            bad_p = pathlib.Path(td) / "bad.json"
            bad_p.write_text("{invalid-json", encoding="utf-8")
            rc_bad, out_bad = self._run_cli(["check-proxyshift-slot", str(bad_p)])
            self.assertEqual(rc_bad, 1)
            self.assertEqual(json.loads(out_bad)["primary_code"], "REJECT_PROXYSHIFT_INVALID_INPUT")

    def test_pure_ast_co_names_and_pbt_gate(self) -> None:
        self.assertEqual(proxyshift_slot_gate_bps.__code__.co_names, ())
        exp4 = run_experiment_4_pbt_and_adversarial_gate()
        self.assertTrue(exp4["adversarial_6_of_6_pass"])
        self.assertEqual(exp4["evil_int_dunders"], 0)
        self.assertEqual(exp4["pbt_passed"], 2000)
        self.assertGreaterEqual(exp4["min_separation_gap_bps"], 31000)

    def test_proofgate_workflow_wires_g96_proxyshift_and_bha(self) -> None:
        wf = (REPO_ROOT / ".github" / "workflows" / "proofgate.yml").read_text(encoding="utf-8")
        self.assertNotIn(chr(36), wf)
        self.assertIn("check-g96 --self-test --sarif-out g96_selftest.sarif", wf)
        self.assertIn("check-proxyshift-slot --self-test --sarif-out proxyshift_slot.sarif", wf)
        self.assertIn("check-bha-whittle --self-test --sarif-out bha_whittle.sarif", wf)


if __name__ == "__main__":
    unittest.main()
