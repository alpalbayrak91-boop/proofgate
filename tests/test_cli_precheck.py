# SPDX-License-Identifier: MIT
"""Clean-room CLI verification suite for ProofGate check-preproof."""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
PG_DIR = REPO_ROOT / "proofgate"


class TestCliCheckPreproofCleanRoom(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.tmpdir = tempfile.TemporaryDirectory()
        cls.empty_cwd = Path(cls.tmpdir.name) / "empty_cwd"
        cls.empty_cwd.mkdir()

    @classmethod
    def tearDownClass(cls) -> None:
        cls.tmpdir.cleanup()

    def _run_clean_room_cli(self, cli_args: list[str]) -> subprocess.CompletedProcess[str]:
        code = (
            f"import sys; sys.path.insert(0, {str(REPO_ROOT)!r}); "
            f"from proofgate.cli import main; "
            f"sys.exit(main({cli_args!r}))"
        )
        cmd = [sys.executable, "-O", "-IB", "-c", code]
        return subprocess.run(cmd, cwd=str(self.empty_cwd), capture_output=True, text=True, timeout=60)

    def test_no_workspace_or_cwd_fallback_in_loader(self) -> None:
        cli_src = (PG_DIR / "cli.py").read_text(encoding="utf-8")
        self.assertNotIn("killa_bees/takvim/teslim/U204", cli_src)
        self.assertNotIn('Path("/workspace")', cli_src)

    def test_clean_room_demo_sarif_without_precheck_module_flag(self) -> None:
        sarif_path = self.empty_cwd / "clean_demo.sarif"
        res = self._run_clean_room_cli(["check-preproof", "--demo", "--sarif-out", str(sarif_path)])
        self.assertEqual(res.returncode, 1, msg=res.stderr)
        payload = json.loads(res.stdout)
        self.assertFalse(payload["qed_accept_allowed"])
        self.assertEqual(payload["sarif_rule_ids"], ["PG-PRE-000", "PG-PRE-001", "PG-PRE-002"])
        self.assertEqual(payload["sarif_levels"], ["note", "error", "warning"])

        sarif_doc = json.loads(sarif_path.read_text(encoding="utf-8"))
        run0 = sarif_doc["runs"][0]
        self.assertEqual(run0["tool"]["driver"]["name"], "ProofGate")
        self.assertEqual(run0["columnKind"], "utf16CodeUnits")
        self.assertEqual(len(run0["results"]), 3)
        for item in run0["results"]:
            self.assertIn("locations", item)
            self.assertEqual(
                item["locations"][0]["physicalLocation"]["artifactLocation"]["uriBaseId"],
                "%SRCROOT%",
            )
            self.assertIn("partialFingerprints", item)
            self.assertIn("proofgate/pg33/v1", item["partialFingerprints"])

    def test_clean_room_strict_unverifiable_exit_2_without_flag(self) -> None:
        res_adv = self._run_clean_room_cli(["check-preproof", "--demo", "--check", "oeis"])
        self.assertEqual(res_adv.returncode, 0, msg=res_adv.stderr)
        self.assertEqual(json.loads(res_adv.stdout)["sarif_levels"], ["warning"])

        sarif_strict = self.empty_cwd / "clean_strict_oeis.sarif"
        res_strict = self._run_clean_room_cli(
            [
                "check-preproof",
                "--demo",
                "--check",
                "oeis",
                "--strict-unverifiable",
                "--kural3-zero-chr36",
                "--sarif-out",
                str(sarif_strict),
            ]
        )
        self.assertEqual(res_strict.returncode, 2, msg=res_strict.stderr)
        self.assertEqual(json.loads(res_strict.stdout)["sarif_levels"], ["error"])
        raw_sarif = sarif_strict.read_text(encoding="utf-8")
        self.assertEqual(raw_sarif.count(chr(36)), 0)
        sarif_obj = json.loads(raw_sarif)
        self.assertNotIn("sarif_schema_uri", sarif_obj)
        self.assertNotIn(chr(36) + "schema", sarif_obj)
        self.assertEqual(sarif_obj.get("version"), "2.1.0")
        self.assertEqual(sarif_obj["runs"][0]["results"][0]["ruleId"], "PG-PRE-002")
        self.assertEqual(sarif_obj["runs"][0]["results"][0]["level"], "error")

    def test_clean_room_no_counterexample_never_grants_qed(self) -> None:
        res = self._run_clean_room_cli(["check-preproof", "--demo", "--check", "erdos11"])
        self.assertEqual(res.returncode, 0, msg=res.stderr)
        payload = json.loads(res.stdout)
        self.assertFalse(payload["qed_accept_allowed"])
        self.assertEqual(payload["sarif_rule_ids"], ["PG-PRE-000"])
        self.assertEqual(payload["receipts"][0]["qed_accept_allowed"], False)

    def test_check_lean_and_signed_receipt_subcommands_intact(self) -> None:
        for subcmd in ("check-lean", "keygen", "sign-receipt", "check-kernel"):
            res = self._run_clean_room_cli([subcmd, "--help"])
            self.assertEqual(res.returncode, 0, msg=res.stderr)
            self.assertIn(subcmd, res.stdout)

    def test_standalone_sarif_vs_proofgate_bridge_locations(self) -> None:
        raw_u204_sarif = self.empty_cwd / "u204_standalone.sarif"
        res_u204 = subprocess.run(
            [sys.executable, "-O", "-B", str(PG_DIR / "precheck_receipt.py"), "--demo", "--sarif-out", str(raw_u204_sarif)],
            cwd=str(self.empty_cwd),
            capture_output=True,
            text=True,
            timeout=30,
        )
        self.assertEqual(res_u204.returncode, 1, msg=res_u204.stderr)
        u204_doc = json.loads(raw_u204_sarif.read_text(encoding="utf-8"))
        u204_results = u204_doc["runs"][0]["results"]
        self.assertEqual(len(u204_results), 3)
        for item in u204_results:
            self.assertNotIn("locations", item)

        bridge_sarif = self.empty_cwd / "bridge_compare.sarif"
        res_bridge = self._run_clean_room_cli(["check-preproof", "--demo", "--sarif-out", str(bridge_sarif)])
        self.assertEqual(res_bridge.returncode, 1, msg=res_bridge.stderr)
        bridge_doc = json.loads(bridge_sarif.read_text(encoding="utf-8"))
        for item in bridge_doc["runs"][0]["results"]:
            self.assertIn("locations", item)
            self.assertIn("partialFingerprints", item)



    def test_real_oeis_match_returns_0_no_counterexample_never_qed(self) -> None:
        snap = self.empty_cwd / "oeis_match.json"
        snap.write_text(json.dumps({"A000045": [0, 1, 1, 2, 3, 5, 8, 13]}), encoding="utf-8")
        sarif_path = self.empty_cwd / "oeis_match.sarif"
        res = self._run_clean_room_cli(
            [
                "check-preproof",
                "--oeis-snapshot",
                str(snap),
                "--oeis-id",
                "A000045",
                "--expected-prefix",
                "0,1,1,2,3,5",
                "--snapshot-label",
                "OEIS-2026-01",
                "--sarif-out",
                str(sarif_path),
            ]
        )
        self.assertEqual(res.returncode, 0, msg=res.stderr + res.stdout)
        payload = json.loads(res.stdout)
        self.assertFalse(payload["qed_accept_allowed"])
        self.assertEqual(payload["sarif_rule_ids"], ["PG-PRE-000"])
        self.assertEqual(payload["sarif_levels"], ["note"])
        rec = payload["receipts"][0]
        self.assertEqual(rec["status"], "NO_COUNTEREXAMPLE")
        self.assertFalse(rec["qed_accept_allowed"])
        self.assertEqual(rec["data_snapshot"], "OEIS-2026-01")
        sarif_doc = json.loads(sarif_path.read_text(encoding="utf-8"))
        run0 = sarif_doc["runs"][0]
        self.assertEqual(len({r["id"] for r in run0["tool"]["driver"]["rules"]}), 129)
        self.assertEqual(len(run0["results"]), 1)
        self.assertEqual(run0["results"][0]["ruleId"], "PG-PRE-000")
        self.assertEqual(run0["results"][0]["level"], "note")

    def test_real_oeis_prefix_mismatch_returns_1_with_concrete_witness(self) -> None:
        snap = self.empty_cwd / "oeis_mismatch.json"
        snap.write_text(json.dumps({"A000045": [0, 1, 1, 2, 3, 5, 8]}), encoding="utf-8")
        sarif_path = self.empty_cwd / "oeis_mismatch.sarif"
        res = self._run_clean_room_cli(
            [
                "check-preproof",
                "--oeis-snapshot",
                str(snap),
                "--oeis-id",
                "A000045",
                "--expected-prefix",
                "0,1,1,2,4,5",
                "--snapshot-label",
                "OEIS-2026-01",
                "--sarif-out",
                str(sarif_path),
            ]
        )
        self.assertEqual(res.returncode, 1, msg=res.stderr + res.stdout)
        payload = json.loads(res.stdout)
        self.assertFalse(payload["qed_accept_allowed"])
        self.assertEqual(payload["sarif_rule_ids"], ["PG-PRE-001"])
        self.assertEqual(payload["sarif_levels"], ["error"])
        rec = payload["receipts"][0]
        self.assertEqual(rec["status"], "COUNTEREXAMPLE_FOUND")
        self.assertFalse(rec["qed_accept_allowed"])
        witness = rec["witness"]
        self.assertEqual(witness["a_number"], "A000045")
        self.assertEqual(witness["mismatch_index"], 4)
        self.assertEqual(witness["expected_value"], 4)
        self.assertEqual(witness["actual_value"], 3)
        sarif_doc = json.loads(sarif_path.read_text(encoding="utf-8"))
        run0 = sarif_doc["runs"][0]
        self.assertEqual(len({r["id"] for r in run0["tool"]["driver"]["rules"]}), 129)
        self.assertEqual(len(run0["results"]), 1)
        self.assertEqual(run0["results"][0]["ruleId"], "PG-PRE-001")
        self.assertEqual(run0["results"][0]["level"], "error")

    def test_real_oeis_absent_record_normal_and_strict(self) -> None:
        snap = self.empty_cwd / "oeis_absent.json"
        snap.write_text(json.dumps({"A000045": [0, 1, 1, 2, 3, 5]}), encoding="utf-8")

        sarif_norm = self.empty_cwd / "oeis_absent_norm.sarif"
        res_norm = self._run_clean_room_cli(
            [
                "check-preproof",
                "--oeis-snapshot",
                str(snap),
                "--oeis-id",
                "A403678",
                "--expected-prefix",
                "1,2,3",
                "--sarif-out",
                str(sarif_norm),
            ]
        )
        self.assertEqual(res_norm.returncode, 0, msg=res_norm.stderr + res_norm.stdout)
        p_norm = json.loads(res_norm.stdout)
        self.assertFalse(p_norm["qed_accept_allowed"])
        self.assertEqual(p_norm["receipts"][0]["status"], "UNVERIFIABLE_LOCAL_DATA")
        self.assertEqual(p_norm["sarif_rule_ids"], ["PG-PRE-002"])
        self.assertEqual(p_norm["sarif_levels"], ["warning"])
        s_norm = json.loads(sarif_norm.read_text(encoding="utf-8"))
        self.assertEqual(len({r["id"] for r in s_norm["runs"][0]["tool"]["driver"]["rules"]}), 129)
        self.assertEqual(len(s_norm["runs"][0]["results"]), 1)
        self.assertEqual(s_norm["runs"][0]["results"][0]["ruleId"], "PG-PRE-002")
        self.assertEqual(s_norm["runs"][0]["results"][0]["level"], "warning")

        sarif_strict = self.empty_cwd / "oeis_absent_strict.sarif"
        res_strict = self._run_clean_room_cli(
            [
                "check-preproof",
                "--oeis-snapshot",
                str(snap),
                "--oeis-id",
                "A403678",
                "--expected-prefix",
                "1,2,3",
                "--strict-unverifiable",
                "--sarif-out",
                str(sarif_strict),
            ]
        )
        self.assertEqual(res_strict.returncode, 2, msg=res_strict.stderr + res_strict.stdout)
        p_strict = json.loads(res_strict.stdout)
        self.assertFalse(p_strict["qed_accept_allowed"])
        self.assertEqual(p_strict["sarif_levels"], ["error"])
        s_strict = json.loads(sarif_strict.read_text(encoding="utf-8"))
        self.assertEqual(len({r["id"] for r in s_strict["runs"][0]["tool"]["driver"]["rules"]}), 129)
        self.assertEqual(s_strict["runs"][0]["results"][0]["ruleId"], "PG-PRE-002")
        self.assertEqual(s_strict["runs"][0]["results"][0]["level"], "error")

    def test_real_oeis_fail_closed_rc2_inputs_schema_size_and_no_arbitrary_module(self) -> None:
        snap = self.empty_cwd / "oeis_valid.json"
        snap.write_text(json.dumps({"A000045": [0, 1, 1, 2, 3, 5]}), encoding="utf-8")

        # Empty job -> rc=2
        self.assertEqual(self._run_clean_room_cli(["check-preproof"]).returncode, 2)

        # Mutual exclusion (--demo + --oeis-snapshot) -> rc=2
        res_mutex = self._run_clean_room_cli(
            ["check-preproof", "--demo", "--oeis-snapshot", str(snap), "--oeis-id", "A000045", "--expected-prefix", "0,1"]
        )
        self.assertEqual(res_mutex.returncode, 2)

        # Empty prefix or malformed prefix -> rc=2
        for bad_pref in ("", "   ", "1,,2", "1,abc", "1.5"):
            res = self._run_clean_room_cli(
                ["check-preproof", "--oeis-snapshot", str(snap), "--oeis-id", "A000045", "--expected-prefix", bad_pref]
            )
            self.assertEqual(res.returncode, 2, msg=f"prefix={bad_pref!r}")

        # Invalid OEIS ID -> rc=2
        res_id = self._run_clean_room_cli(
            ["check-preproof", "--oeis-snapshot", str(snap), "--oeis-id", "BAD123", "--expected-prefix", "0,1"]
        )
        self.assertEqual(res_id.returncode, 2)

        # Corrupt JSON, BOM, duplicate keys, non-dict, bool-as-int, empty list -> rc=2
        bad_payloads = {
            "corrupt.json": b"{not json",
            "bom.json": bytes([0xEF, 0xBB, 0xBF]) + b'{"A000045": [0, 1]}',
            "dup.json": b'{"A000045": [0, 1], "A000045": [0, 2]}',
            "list_root.json": b"[1, 2, 3]",
            "bool_val.json": b'{"A000045": [0, true]}',
            "empty_seq.json": b'{"A000045": []}',
            "bad_key.json": b'{"NOT_OEIS": [1, 2]}',
        }
        for fname, raw in bad_payloads.items():
            bf = self.empty_cwd / fname
            bf.write_bytes(raw)
            res = self._run_clean_room_cli(
                ["check-preproof", "--oeis-snapshot", str(bf), "--oeis-id", "A000045", "--expected-prefix", "0,1"]
            )
            self.assertEqual(res.returncode, 2, msg=f"file={fname}")

        # Oversized snapshot (>10 MiB) rejected fail-closed -> rc=2
        from proofgate import precheck_receipt as pr_mod
        big_file = self.empty_cwd / "big_snap.json"
        big_file.write_bytes(b"{" + b" " * 2048 + b"}")
        with self.assertRaises(ValueError):
            pr_mod.load_oeis_snapshot_json(big_file, max_bytes=1024)

        # Arbitrary module loading flag removed/rejected -> rc=2
        res_mod = self._run_clean_room_cli(["check-preproof", "--demo", "--precheck-module", str(snap)])
        self.assertEqual(res_mod.returncode, 2)


if __name__ == "__main__":
    unittest.main(verbosity=2)
