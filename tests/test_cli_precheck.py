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
        self.assertIn("sarif_schema_uri", sarif_obj)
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


if __name__ == "__main__":
    unittest.main(verbosity=2)
