# SPDX-License-Identifier: MIT
"""Regression tests for fail-closed CLI error handling in slsa-attest, diff-lean, and merkle-root."""
from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path


class TestCliSlsaDiffMerkleFailClosed(unittest.TestCase):
    def _run(self, *args: str, env_override: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
        env = dict(os.environ)
        if env_override:
            for k, v in env_override.items():
                if v == "":
                    env.pop(k, None)
                else:
                    env[k] = v
        return subprocess.run(
            [sys.executable, "-m", "proofgate.cli", *args],
            capture_output=True,
            text=True,
            env=env,
        )

    def test_diff_lean_missing_file_returns_clean_error_without_traceback(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            head = Path(td) / "head.lean"
            head.write_text("theorem a : True := trivial\n", encoding="utf-8")
            p = self._run("diff-lean", str(Path(td) / "missing.lean"), str(head))
            self.assertEqual(p.returncode, 1)
            self.assertNotIn("Traceback", p.stderr)
            self.assertEqual(json.loads(p.stdout)["primary_code"], "REJECT_FILE_READ_ERROR")

    def test_merkle_root_missing_file_returns_clean_error_without_traceback(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            p = self._run("merkle-root", str(Path(td) / "missing.bin"))
            self.assertEqual(p.returncode, 1)
            self.assertNotIn("Traceback", p.stderr)
            self.assertEqual(json.loads(p.stdout)["primary_code"], "REJECT_FILE_READ_ERROR")

    def test_slsa_attest_missing_file_and_fail_closed_key_and_verify(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            art = Path(td) / "artifact.tar.gz"
            art.write_bytes(b"payload-bytes")

            p_miss = self._run("slsa-attest", str(Path(td) / "missing.tar.gz"), "--ephemeral-key")
            self.assertEqual(p_miss.returncode, 1)
            self.assertNotIn("Traceback", p_miss.stderr)
            self.assertEqual(json.loads(p_miss.stdout)["primary_code"], "REJECT_FILE_READ_ERROR")

            p_env = self._run(
                "slsa-attest",
                str(art),
                "--hmac-key-env",
                "PROOFGATE_TEST_UNSET_KEY",
                env_override={"PROOFGATE_TEST_UNSET_KEY": ""},
            )
            self.assertEqual(p_env.returncode, 1)
            self.assertEqual(json.loads(p_env.stdout)["primary_code"], "REJECT_EMPTY_HMAC_KEY")

            p_ver = self._run("slsa-attest", str(art), "--verify")
            self.assertEqual(p_ver.returncode, 1)
            self.assertEqual(json.loads(p_ver.stdout)["primary_code"], "REJECT_VERIFY_WITHOUT_KEY")

            p_ok = self._run("slsa-attest", str(art), "--merkle", "--ephemeral-key", "--verify")
            self.assertEqual(p_ok.returncode, 0)
            self.assertEqual(json.loads(p_ok.stdout)["verification"]["verdict"], "ACCEPT")


if __name__ == "__main__":
    unittest.main()
