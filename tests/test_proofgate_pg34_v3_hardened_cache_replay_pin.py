# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: Apache-2.0
import contextlib
import io
import json
import unittest
from pathlib import Path

from proofgate.cli import main as cli_main
from proofgate.pg34_v3_hardened_cache_replay_pin import (
    audit_ci_invocation_mode_v3,
    compute_certified_cache_key_v3,
    compute_largest_import_closed_restorable_v3,
    pg34_v3_gate_bps,
    run_pg34_v3_suite_32,
    to_sarif_v210,
    verify_statement_pin_and_claim_map_v3,
)


class TestPg34V3HardenedCacheReplayPin(unittest.TestCase):
    def test_pg34_v3_suite_32_zero_fp_zero_fn(self):
        rep = run_pg34_v3_suite_32()
        self.assertEqual(rep["total"], 32)
        self.assertEqual(rep["tp"], 21)
        self.assertEqual(rep["tn"], 11)
        self.assertEqual(rep["fp"], 0)
        self.assertEqual(rep["fn"], 0)
        self.assertEqual(rep["recall_bps"], 10000)
        self.assertEqual(rep["fpr_bps"], 0)
        self.assertIs(rep["all_passed"], True)
        self.assertEqual(rep["verdict"], "ACCEPT")

    def test_pg34_v3_supermodular_gate_hessian_and_bounds(self):
        for s1 in range(60, 100, 5):
            for s2 in range(60, 100, 5):
                h12 = (
                    pg34_v3_gate_bps(s1 + 1, s2 + 1, 80, 80, 80)
                    - pg34_v3_gate_bps(s1 + 1, s2, 80, 80, 80)
                    - pg34_v3_gate_bps(s1, s2 + 1, 80, 80, 80)
                    + pg34_v3_gate_bps(s1, s2, 80, 80, 80)
                )
                self.assertEqual(h12, 2)
        self.assertEqual(pg34_v3_gate_bps(-1, 80, 80, 80, 80), -29000)
        self.assertEqual(pg34_v3_gate_bps(101, 80, 80, 80, 80), -29000)
        self.assertEqual(pg34_v3_gate_bps(59, 80, 80, 80, 80), -26000)
        self.assertEqual(pg34_v3_gate_bps(60, 60, 60, 60, 60), 4200)
        self.assertEqual(pg34_v3_gate_bps(True, 80, 80, 80, 80), -30000)

    def test_pg34_v3_sarif_export(self):
        sarif = to_sarif_v210(
            "pg34-v3-audit",
            [{"rule_id": "PG34-D1", "message": "unsafe trust flag", "uri": "ci.yml"}],
        )
        self.assertEqual(sarif["version"], "2.1.0")
        self.assertEqual(len(sarif["runs"][0]["results"]), 1)

    def test_pg34_v3_cli_subcommand_json_and_sarif(self):
        buf_json = io.StringIO()
        with contextlib.redirect_stdout(buf_json):
            rc = cli_main(["check-pg34-v3", "--self-test", "--format", "json"])
        self.assertEqual(rc, 0)
        out_json = json.loads(buf_json.getvalue())
        self.assertEqual(out_json["verdict"], "ACCEPT")
        self.assertEqual(out_json["total"], 32)
        self.assertEqual(out_json["tp"], 21)
        self.assertEqual(out_json["tn"], 11)
        self.assertEqual(out_json["fp"], 0)
        self.assertEqual(out_json["fn"], 0)

        buf_sarif = io.StringIO()
        with contextlib.redirect_stdout(buf_sarif):
            rc_sarif = cli_main(["check-pg34-v3", "--self-test", "--format", "sarif"])
        self.assertEqual(rc_sarif, 0)
        out_sarif = json.loads(buf_sarif.getvalue())
        self.assertEqual(out_sarif["version"], "2.1.0")

    def test_kural3_zero_chr36_in_artifacts(self):
        for rel in (
            "proofgate/pg34_v3_hardened_cache_replay_pin.py",
            "formal/ProofGatePg34V3HardenedCacheReplayPinSoundness.lean",
            "tests/test_proofgate_pg34_v3_hardened_cache_replay_pin.py",
            "github/proofgate/proofgate/pg34_v3_hardened_cache_replay_pin.py",
            "github/proofgate/formal/ProofGatePg34V3HardenedCacheReplayPinSoundness.lean",
            "github/proofgate/tests/test_proofgate_pg34_v3_hardened_cache_replay_pin.py",
        ):
            p = Path(rel)
            if p.exists():
                self.assertNotIn(chr(36), p.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
