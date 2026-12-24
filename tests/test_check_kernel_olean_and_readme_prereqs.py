# SPDX-License-Identifier: MIT
"""Executable README prerequisites & direct .olean replay/tampering tests for check-kernel."""

from __future__ import annotations

import json
import pathlib
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

from proofgate.leanchecker_bridge import LeanToolchain, discover_lean_toolchain, replay_lean_kernel

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
README_PATH = REPO_ROOT / "README.md"


def _run_cli(*args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, "-m", "proofgate.cli", *args],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )


class TestCheckKernelOleanAndReadmePrereqs(unittest.TestCase):
    def test_readme_documents_lean_437_prereqs_and_olean_tamper_flow(self) -> None:
        readme = README_PATH.read_text(encoding="utf-8")
        required_snippets = [
            "Lean 4.37.1 + `leanchecker` Prerequisites",
            "leanprover/lean4:v4.37.1",
            "lean-4.37.1-linux.tar.zst",
            "lean --trust=0 -DwarningAsError=true -o Proof.olean Proof.lean",
            "proofgate check-kernel Proof.olean --require-toolchain --format json",
            "REJECT_LEANCHECKER_REPLAY",
        ]
        for snippet in required_snippets:
            self.assertIn(snippet, readme, f"Missing README snippet: {snippet}")

    def test_non_utf8_lean_source_fails_closed_without_traceback(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            bad = pathlib.Path(tmp) / "BadBinary.lean"
            bad.write_bytes(bytes([0x80, 0x81, 0xFE, 0xFF, 0x00]) + b"bad-binary-payload")
            proc = _run_cli("check-kernel", str(bad), "--require-toolchain", "--format", "json")
            self.assertEqual(proc.returncode, 1)
            self.assertNotIn("Traceback", proc.stdout + proc.stderr)
            payload = json.loads(proc.stdout)
            self.assertEqual(payload["verdict"], "REJECT")
            self.assertEqual(payload["primary_code"], "REJECT_LEAN_COMPILE")

    def test_olean_with_also_static_gate_rejected_cleanly(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            ol = pathlib.Path(tmp) / "Dummy.olean"
            ol.write_bytes(b"olean" + bytes([4, 1]) + b"dummy" + bytes([0xFF, 0xFE]))
            proc = _run_cli("check-kernel", str(ol), "--also-static-gate", "--format", "json")
            self.assertEqual(proc.returncode, 1)
            self.assertNotIn("Traceback", proc.stdout + proc.stderr)
            payload = json.loads(proc.stdout)
            self.assertEqual(payload["verdict"], "REJECT")
            self.assertEqual(payload["primary_code"], "REJECT_KERNEL_INVALID_ARGS")

    def test_olean_replay_missing_toolchain_fail_closed_without_traceback(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            ol = pathlib.Path(tmp) / "Proof.olean"
            ol.write_bytes((b"olean" + bytes([4, 1, 0xFF, 0xFE, 0])) * 32)
            with mock.patch("proofgate.leanchecker_bridge.discover_lean_toolchain", return_value=None):
                res = replay_lean_kernel(ol, require_toolchain=True)
            self.assertEqual(res.verdict, "REJECT")
            self.assertEqual(res.primary_code, "REJECT_LEANCHECKER_REPLAY")
            self.assertIsNotNone(res.file_sha256)
            self.assertEqual(res.file_bytes, ol.stat().st_size)

    def test_olean_replay_mocked_accept_and_tamper_reject(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            ol = pathlib.Path(tmp) / "Proof.olean"
            ol.write_bytes((b"olean" + bytes([4, 1, 0])) * 64)
            fake_tc = LeanToolchain(
                lean_bin="/fake/bin/lean",
                leanchecker_bin="/fake/bin/leanchecker",
                stdlib_dir="/fake/lib/lean",
                toolchain_name="lean-4.37.1-mock",
            )
            ok_proc = subprocess.CompletedProcess(["/fake/bin/leanchecker", "PgTarget"], 0, "", "")
            bad_proc = subprocess.CompletedProcess(
                ["/fake/bin/leanchecker", "PgTarget"],
                1,
                "",
                "leanchecker found a problem in PgTarget\n(kernel) tampered declaration",
            )
            sig_proc = subprocess.CompletedProcess(["/fake/bin/leanchecker", "PgTarget"], -11, "", "")
            with mock.patch("proofgate.leanchecker_bridge.discover_lean_toolchain", return_value=fake_tc):
                with mock.patch("proofgate.leanchecker_bridge.subprocess.run", return_value=ok_proc):
                    res_ok = replay_lean_kernel(ol, require_toolchain=True)
                self.assertEqual(res_ok.verdict, "ACCEPT")
                self.assertEqual(res_ok.primary_code, "KERNEL_REPLAY_ACCEPT")
                self.assertEqual(res_ok.leanchecker_rc, 0)
                self.assertIsNone(res_ok.lean_rc)

                with mock.patch("proofgate.leanchecker_bridge.subprocess.run", return_value=bad_proc):
                    res_bad = replay_lean_kernel(ol, require_toolchain=True)
                self.assertEqual(res_bad.verdict, "REJECT")
                self.assertEqual(res_bad.primary_code, "REJECT_LEANCHECKER_REPLAY")
                self.assertEqual(res_bad.leanchecker_rc, 1)

                with mock.patch("proofgate.leanchecker_bridge.subprocess.run", return_value=sig_proc):
                    res_sig = replay_lean_kernel(ol, require_toolchain=True)
                self.assertEqual(res_sig.verdict, "REJECT")
                self.assertEqual(res_sig.primary_code, "REJECT_LEANCHECKER_REPLAY")
                self.assertEqual(res_sig.leanchecker_rc, -11)

    def test_live_olean_accept_and_byte_tamper_reject_when_toolchain_present(self) -> None:
        tc = discover_lean_toolchain()
        if tc is None:
            self.skipTest("Lean 4 + leanchecker toolchain not installed in this environment")
        with tempfile.TemporaryDirectory() as tmp:
            tdir = pathlib.Path(tmp)
            src = tdir / "Proof.lean"
            ol = tdir / "Proof.olean"
            src.write_text(
                "set_option autoImplicit false\n"
                "theorem demo (n : Nat) : n + 0 = n := by rfl\n"
                "#print axioms demo\n",
                encoding="utf-8",
            )
            c_proc = subprocess.run(
                [tc.lean_bin, "-R", str(tdir), "--trust=0", "-DwarningAsError=true", "-o", str(ol), str(src)],
                cwd=str(tdir),
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(c_proc.returncode, 0, c_proc.stderr)
            self.assertTrue(ol.is_file())

            p_ok = _run_cli("check-kernel", str(ol), "--require-toolchain", "--format", "json")
            self.assertEqual(p_ok.returncode, 0, p_ok.stdout + p_ok.stderr)
            self.assertNotIn("Traceback", p_ok.stdout + p_ok.stderr)
            j_ok = json.loads(p_ok.stdout)
            self.assertEqual(j_ok["verdict"], "ACCEPT")
            self.assertEqual(j_ok["primary_code"], "KERNEL_REPLAY_ACCEPT")
            self.assertEqual(j_ok["leanchecker_rc"], 0)

            clean_bytes = ol.read_bytes()
            for offset in (0, 64):
                tampered = bytearray(clean_bytes)
                tampered[offset] ^= 0xFF
                ol.write_bytes(tampered)
                p_bad = _run_cli("check-kernel", str(ol), "--require-toolchain", "--format", "json")
                self.assertEqual(p_bad.returncode, 1, f"Expected RC=1 at offset {offset}: {p_bad.stdout}")
                self.assertNotIn("Traceback", p_bad.stdout + p_bad.stderr)
                j_bad = json.loads(p_bad.stdout)
                self.assertEqual(j_bad["verdict"], "REJECT")
                self.assertEqual(j_bad["primary_code"], "REJECT_LEANCHECKER_REPLAY")
                self.assertNotEqual(j_bad["leanchecker_rc"], 0)


if __name__ == "__main__":
    unittest.main()
