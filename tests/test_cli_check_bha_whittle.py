# SPDX-License-Identifier: MIT
"""CLI, SARIF v2.1.0, Pure-AST & Lock-80 SpendGuard tests for check-bha-whittle."""
from __future__ import annotations

import contextlib
import io
import json
import pathlib
import tempfile
import unittest

from proofgate.bha_whittle_sarif_gate import (
    bha_whittle_5ring_gate_bps,
    build_bha_whittle_selftest_bundle,
)
from proofgate.cli import main as cli_main


class TestCliCheckBhaWhittle(unittest.TestCase):
    def _run_cli(self, argv: list[str]) -> tuple[int, str]:
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = cli_main(argv)
        return rc, buf.getvalue()

    def test_self_test_accept_and_sarif_zero_chr36(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            sarif_p = pathlib.Path(td) / "bha.sarif"
            rc, out = self._run_cli(["check-bha-whittle", "--self-test", "--sarif-out", str(sarif_p)])
            self.assertEqual(rc, 0)
            self.assertNotIn(chr(36), out)
            data = json.loads(out)
            self.assertEqual(data["verdict"], "ACCEPT")
            self.assertEqual(data["gate_5ring_bps"], 100000)
            self.assertTrue(data["co_names_empty"])
            self.assertEqual(len(data["rfc6962_merkle_root"]), 64)
            raw_sarif = sarif_p.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), raw_sarif)
            sdoc = json.loads(raw_sarif)
            self.assertEqual(sdoc["version"], "2.1.0")
            self.assertEqual(sdoc["runs"][0]["properties"]["verdict"], "ACCEPT")

    def test_adversarial_demo_rejects_all_4_rules(self) -> None:
        rc, out = self._run_cli(["check-bha-whittle", "--adversarial-demo", "--format", "sarif"])
        self.assertEqual(rc, 1)
        self.assertNotIn(chr(36), out)
        sdoc = json.loads(out)
        rule_ids = {r["ruleId"] for r in sdoc["runs"][0]["results"]}
        self.assertEqual(rule_ids, {"PG-BHAW-001", "PG-BHAW-002", "PG-BHAW-003", "PG-BHAW-004"})

    def test_bundle_json_and_junit_output(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            good_p = pathlib.Path(td) / "bha_good.json"
            good_p.write_text(json.dumps(build_bha_whittle_selftest_bundle()), encoding="utf-8")
            rc, out = self._run_cli(["check-bha-whittle", str(good_p), "--format", "junit"])
            self.assertEqual(rc, 0)
            self.assertIn("ProofGate.BHAWhittleV120", out)

            bad_p = pathlib.Path(td) / "bha_bad.json"
            bad_p.write_text("[1,2,3]", encoding="utf-8")
            rc_bad, out_bad = self._run_cli(["check-bha-whittle", str(bad_p)])
            self.assertEqual(rc_bad, 1)
            self.assertEqual(json.loads(out_bad)["primary_code"], "REJECT_BHA_WHITTLE_INVALID_INPUT")

    def test_pure_ast_5ring_gate_type_spoofing_fail_closed(self) -> None:
        self.assertEqual(bha_whittle_5ring_gate_bps.__code__.co_names, ())
        self.assertEqual(bha_whittle_5ring_gate_bps(True, 100, 100, 100, 100), -38000)
        self.assertEqual(bha_whittle_5ring_gate_bps(101, 100, 100, 100, 100), -34000)
        self.assertEqual(bha_whittle_5ring_gate_bps(59, 100, 100, 100, 100), -30000)
        self.assertEqual(bha_whittle_5ring_gate_bps(100, 100, 100, 100, 100), 100000)


    def test_action_runner_check_bha_whittle_sarif_zero_chr36(self) -> None:
        import os
        from proofgate.action_runner import run_from_env as action_main

        with tempfile.TemporaryDirectory() as td:
            sarif_p = pathlib.Path(td) / "action_bha.sarif"
            env_patch = {
                "INPUT_MODE": "check-bha-whittle",
                "INPUT_TARGET": "--self-test",
                "INPUT_FORMAT": "json",
                "INPUT_SARIF_OUT": str(sarif_p),
            }
            old_env = {k: os.environ.get(k) for k in env_patch}
            try:
                os.environ.update(env_patch)
                buf = io.StringIO()
                with contextlib.redirect_stdout(buf):
                    rc = action_main()
            finally:
                for k, v in old_env.items():
                    if v is None:
                        os.environ.pop(k, None)
                    else:
                        os.environ[k] = v
            self.assertEqual(rc, 0)
            self.assertNotIn(chr(36), buf.getvalue())
            self.assertEqual(json.loads(buf.getvalue())["verdict"], "ACCEPT")
            raw_sarif = sarif_p.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), raw_sarif)
            self.assertEqual(json.loads(raw_sarif)["version"], "2.1.0")


if __name__ == "__main__":
    unittest.main()
