# SPDX-License-Identifier: MIT
"""Regression tests for fail-closed C++ leanchecker replay in check-olean-policy --no-compile."""
from __future__ import annotations

import ast
import json
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

from proofgate.strict_olean_policy import (
    StrictOleanAuditPolicyV2,
    audit_and_seal_olean_project,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN_BIN = shutil.which("lean") or (
    str(pathlib.Path.home() / ".elan" / "bin" / "lean")
    if (pathlib.Path.home() / ".elan" / "bin" / "lean").is_file()
    else None
)
LEANCHECKER_BIN = shutil.which("leanchecker") or (
    str(pathlib.Path.home() / ".elan" / "bin" / "leanchecker")
    if (pathlib.Path.home() / ".elan" / "bin" / "leanchecker").is_file()
    else None
)


def _run_cli(*args: str) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    if LEAN_BIN:
        lean_dir = str(pathlib.Path(LEAN_BIN).parent)
        env["PATH"] = f"{lean_dir}{os.pathsep}{env.get('PATH', '')}"
    return subprocess.run(
        [sys.executable, "-m", "proofgate.cli", *args],
        cwd=str(REPO_ROOT),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )


class TestOleanPolicyNoCompileKernelReplayUnit(unittest.TestCase):
    def test_01_hygiene_spdx_zero_dollar_zero_assert(self) -> None:
        for p in (
            pathlib.Path(__file__),
            REPO_ROOT / "proofgate" / "strict_olean_policy.py",
        ):
            raw = p.read_bytes()
            txt = raw.decode("utf-8")
            self.assertTrue(txt.startswith("# SPDX-License-Identifier: MIT"))
            self.assertEqual(txt.count(chr(36)), 0)
            bad_ctrl = [b for b in raw if b < 32 and b not in (9, 10, 13)]
            self.assertEqual(bad_ctrl, [])
            raw_asserts = sum(1 for n in ast.walk(ast.parse(txt)) if isinstance(n, ast.Assert))
            self.assertEqual(raw_asserts, 0)

    def test_02_no_compile_missing_leanchecker_fails_closed(self) -> None:
        ok_policy = subprocess.CompletedProcess(["lean"], 0, "PG_POLICY_NONCE_START|0123456789abcdef0123456789abcdef\nPG_POLICY_AUDITED_MOD|Demo\nPG_POLICY_OK|1|0123456789abcdef0123456789abcdef\nPG_POLICY_NONCE_END|0123456789abcdef0123456789abcdef\n", "")
        with tempfile.TemporaryDirectory() as td:
            proj = pathlib.Path(td)
            (proj / "Demo.olean").write_bytes(b"olean" + bytes([4, 1, 0xFF, 0xFE]) * 16)
            with mock.patch("proofgate.strict_olean_policy._discover_lean_binary", return_value="/fake/bin/lean"), mock.patch("proofgate.strict_olean_policy.secrets.token_hex", return_value="0123456789abcdef0123456789abcdef"), \
                 mock.patch("proofgate.strict_olean_policy._discover_leanchecker_binary", return_value=None), \
                 mock.patch("proofgate.strict_olean_policy._run_subprocess_with_deadline", return_value=(ok_policy, False)):
                res = audit_and_seal_olean_project(
                    proj,
                    "Demo",
                    policy=StrictOleanAuditPolicyV2.zero_axiom(),
                    compile_sources=False,
                    seal_olean=True,
                )
        self.assertEqual(res["verdict"], "REJECT")
        self.assertFalse(res["passed"])
        self.assertFalse(res["sealed"])
        self.assertIsNone(res["merkle_root_sha256"])
        self.assertEqual(res["primary_code"], "REJECT_LEANCHECKER_MISSING")
        self.assertIn("REJECT_LEANCHECKER_MISSING", res["violations"])

    def test_03_no_compile_leanchecker_nonzero_and_signal_reject_and_never_seal(self) -> None:
        ok_policy = subprocess.CompletedProcess(["lean"], 0, "PG_POLICY_NONCE_START|0123456789abcdef0123456789abcdef\nPG_POLICY_AUDITED_MOD|Demo\nPG_POLICY_OK|1|0123456789abcdef0123456789abcdef\nPG_POLICY_NONCE_END|0123456789abcdef0123456789abcdef\n", "")
        for bad_rc, seal_flag in ((1, True), (1, False), (-11, True)):
            bad_lc = subprocess.CompletedProcess(
                ["/fake/bin/leanchecker", "Demo"],
                bad_rc,
                "",
                "leanchecker found a problem in Demo\n(kernel) kernel type checker error",
            )
            with tempfile.TemporaryDirectory() as td:
                proj = pathlib.Path(td)
                (proj / "Demo.olean").write_bytes(b"olean" + bytes([4, 1, 0xFF, 0xFE]) * 16)

                def _fake_run(cmd, *args, **kwargs):
                    if cmd and str(cmd[0]).endswith("leanchecker"):
                        return bad_lc, False
                    return ok_policy, False

                with mock.patch("proofgate.strict_olean_policy._discover_lean_binary", return_value="/fake/bin/lean"), mock.patch("proofgate.strict_olean_policy.secrets.token_hex", return_value="0123456789abcdef0123456789abcdef"), \
                     mock.patch("proofgate.strict_olean_policy._discover_leanchecker_binary", return_value="/fake/bin/leanchecker"), \
                     mock.patch("proofgate.strict_olean_policy._run_subprocess_with_deadline", side_effect=_fake_run):
                    res = audit_and_seal_olean_project(
                        proj,
                        "Demo",
                        policy=StrictOleanAuditPolicyV2.zero_axiom(),
                        compile_sources=False,
                        seal_olean=seal_flag,
                    )
            self.assertEqual(res["verdict"], "REJECT")
            self.assertFalse(res["passed"])
            self.assertFalse(res["sealed"])
            self.assertIsNone(res["merkle_root_sha256"])
            self.assertEqual(res["primary_code"], "REJECT_LEANCHECKER_REPLAY")
            self.assertEqual(res["leanchecker_rc"], bad_rc)

    def test_04_no_compile_leanchecker_timeout_fails_closed(self) -> None:
        ok_policy = subprocess.CompletedProcess(["lean"], 0, "PG_POLICY_NONCE_START|0123456789abcdef0123456789abcdef\nPG_POLICY_AUDITED_MOD|Demo\nPG_POLICY_OK|1|0123456789abcdef0123456789abcdef\nPG_POLICY_NONCE_END|0123456789abcdef0123456789abcdef\n", "")
        with tempfile.TemporaryDirectory() as td:
            proj = pathlib.Path(td)
            (proj / "Demo.olean").write_bytes(b"olean" + bytes([4, 1, 0xFF, 0xFE]) * 16)

            def _fake_run(cmd, *args, **kwargs):
                if cmd and str(cmd[0]).endswith("leanchecker"):
                    return None, True
                return ok_policy, False

            with mock.patch("proofgate.strict_olean_policy._discover_lean_binary", return_value="/fake/bin/lean"), mock.patch("proofgate.strict_olean_policy.secrets.token_hex", return_value="0123456789abcdef0123456789abcdef"), \
                 mock.patch("proofgate.strict_olean_policy._discover_leanchecker_binary", return_value="/fake/bin/leanchecker"), \
                 mock.patch("proofgate.strict_olean_policy._run_subprocess_with_deadline", side_effect=_fake_run):
                res = audit_and_seal_olean_project(
                    proj,
                    "Demo",
                    policy=StrictOleanAuditPolicyV2.zero_axiom(),
                    compile_sources=False,
                    seal_olean=True,
                    timeout_sec=5,
                )
        self.assertEqual(res["verdict"], "REJECT")
        self.assertFalse(res["sealed"])
        self.assertEqual(res["primary_code"], "REJECT_TOTAL_TIMEOUT_EXCEEDED")
        self.assertIsNone(res["leanchecker_rc"])

    def test_05_no_compile_leanchecker_pass_accepts_and_seals(self) -> None:
        ok_policy = subprocess.CompletedProcess(["lean"], 0, "PG_POLICY_NONCE_START|0123456789abcdef0123456789abcdef\nPG_POLICY_AUDITED_MOD|Demo\nPG_POLICY_OK|1|0123456789abcdef0123456789abcdef\nPG_POLICY_NONCE_END|0123456789abcdef0123456789abcdef\n", "")
        ok_lc = subprocess.CompletedProcess(["/fake/bin/leanchecker", "Demo"], 0, "", "")
        with tempfile.TemporaryDirectory() as td:
            proj = pathlib.Path(td)
            (proj / "Demo.olean").write_bytes(b"olean" + bytes([4, 1, 0x00, 0x01]) * 16)

            def _fake_run(cmd, *args, **kwargs):
                if cmd and str(cmd[0]).endswith("leanchecker"):
                    return ok_lc, False
                return ok_policy, False

            with mock.patch("proofgate.strict_olean_policy._discover_lean_binary", return_value="/fake/bin/lean"), mock.patch("proofgate.strict_olean_policy.secrets.token_hex", return_value="0123456789abcdef0123456789abcdef"), \
                 mock.patch("proofgate.strict_olean_policy._discover_leanchecker_binary", return_value="/fake/bin/leanchecker"), \
                 mock.patch("proofgate.strict_olean_policy._run_subprocess_with_deadline", side_effect=_fake_run):
                res = audit_and_seal_olean_project(
                    proj,
                    "Demo",
                    policy=StrictOleanAuditPolicyV2.zero_axiom(),
                    compile_sources=False,
                    seal_olean=True,
                )
        self.assertEqual(res["verdict"], "ACCEPT")
        self.assertTrue(res["passed"])
        self.assertTrue(res["sealed"])
        self.assertTrue(res["kernel_replay_verified"])
        self.assertEqual(res["kernel_replay_modules"], ["Demo"])
        self.assertEqual(res["leanchecker_rc"], 0)
        self.assertIsNotNone(res["merkle_root_sha256"])

    def test_06_cli_direct_binary_olean_path_no_utf8_traceback(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            proj = pathlib.Path(td)
            ol = proj / "BinaryTarget.olean"
            ol.write_bytes(bytes([0x80, 0x81, 0xFE, 0xFF, 0x00]) * 32)
            proc = _run_cli("check-olean-policy", str(ol), "--no-compile", "--format", "json")
            self.assertEqual(proc.returncode, 1)
            self.assertNotIn("Traceback", proc.stdout + proc.stderr)
            self.assertNotIn("UnicodeDecodeError", proc.stdout + proc.stderr)
            payload = json.loads(proc.stdout)
            self.assertEqual(payload["verdict"], "REJECT")

    def test_08_no_compile_no_seal_replays_external_transitive_audited_modules(self) -> None:
        ok_policy = subprocess.CompletedProcess(
            ["lean"],
            0,
            "PG_POLICY_NONCE_START|0123456789abcdef0123456789abcdef" + chr(10) + "PG_POLICY_AUDITED_MOD|Target" + chr(10) + "PG_POLICY_AUDITED_MOD|ExtHelper" + chr(10) + "PG_POLICY_OK|2|0123456789abcdef0123456789abcdef" + chr(10) + "PG_POLICY_NONCE_END|0123456789abcdef0123456789abcdef" + chr(10),
            "",
        )
        replayed: list[str] = []

        def _fake_run(cmd, *args, **kwargs):
            if cmd and str(cmd[0]).endswith("leanchecker"):
                replayed.append(str(cmd[1]))
                if cmd[1] == "ExtHelper":
                    return subprocess.CompletedProcess(cmd, 1, "", "(kernel) tampered ExtHelper"), False
                return subprocess.CompletedProcess(cmd, 0, "", ""), False
            return ok_policy, False

        with tempfile.TemporaryDirectory() as td:
            proj = pathlib.Path(td)
            (proj / "Target.olean").write_bytes(b"olean" + bytes([4, 1, 0, 1]) * 16)
            with mock.patch("proofgate.strict_olean_policy._discover_lean_binary", return_value="/fake/bin/lean"), mock.patch("proofgate.strict_olean_policy.secrets.token_hex", return_value="0123456789abcdef0123456789abcdef"), (
                 mock.patch("proofgate.strict_olean_policy._discover_leanchecker_binary", return_value="/fake/bin/leanchecker")
            ), mock.patch("proofgate.strict_olean_policy._run_subprocess_with_deadline", side_effect=_fake_run):
                res = audit_and_seal_olean_project(
                    proj,
                    "Target",
                    policy=StrictOleanAuditPolicyV2.zero_axiom(),
                    compile_sources=False,
                    seal_olean=False,
                )
        self.assertEqual(replayed, ["Target", "ExtHelper"])
        self.assertEqual(res["verdict"], "REJECT")
        self.assertEqual(res["primary_code"], "REJECT_LEANCHECKER_REPLAY")
        self.assertEqual(res["leanchecker_rc"], 1)



@unittest.skipUnless(
    LEAN_BIN is not None and LEANCHECKER_BIN is not None,
    "Lean 4 + leanchecker required for live offset-1024 tamper regression",
)
class TestOleanPolicyNoCompileLiveOffset1024(unittest.TestCase):
    def test_07_live_clean_olean_accepts_and_offset_1024_tamper_rejected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="pg_live_1024_") as td:
            proj = pathlib.Path(td)
            src = proj / "Proof.lean"
            ol = proj / "Proof.olean"
            src.write_text(
                "set_option autoImplicit false\n"
                "theorem demo (n : Nat) : n + 0 = n := by rfl\n",
                encoding="utf-8",
            )
            env = os.environ.copy()
            env["PATH"] = f"{pathlib.Path(LEAN_BIN).parent}{os.pathsep}{env.get('PATH', '')}"
            c_proc = subprocess.run(
                [LEAN_BIN, "--trust=0", "-DwarningAsError=true", "-R", str(proj), "-o", str(ol), str(src)],
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(c_proc.returncode, 0, c_proc.stderr)
            clean_bytes = ol.read_bytes()
            self.assertGreater(len(clean_bytes), 1025)

            # 1. Clean .olean with --no-compile via CLI (direct .olean path) -> ACCEPT + sealed + kernel_replay_verified
            p_ok = _run_cli("check-olean-policy", str(ol), "--no-compile", "--format", "json")
            self.assertEqual(p_ok.returncode, 0, p_ok.stdout + p_ok.stderr)
            self.assertNotIn("Traceback", p_ok.stdout + p_ok.stderr)
            j_ok = json.loads(p_ok.stdout)
            self.assertEqual(j_ok["verdict"], "ACCEPT")
            self.assertTrue(j_ok["sealed"])
            self.assertTrue(j_ok["kernel_replay_verified"])
            self.assertEqual(j_ok["leanchecker_rc"], 0)

            # 2. Find a payload byte offset rejected by leanchecker (1024 first for Lean 4.37.1; portable across 4.36.0+)
            env_lc = env.copy()
            env_lc["LEAN_PATH"] = str(proj)
            candidate_offsets = [1024] + list(range(256, len(clean_bytes) - 64, 64)) + [64, 0]
            tamper_offset = None
            lc_proc = None
            fallback_hit = None
            for off in candidate_offsets:
                if off >= len(clean_bytes):
                    continue
                tampered = bytearray(clean_bytes)
                tampered[off] ^= 0xFF
                ol.write_bytes(bytes(tampered))
                probe = subprocess.run(
                    [LEANCHECKER_BIN, "Proof"],
                    env=env_lc,
                    capture_output=True,
                    text=True,
                    check=False,
                )
                if probe.returncode == 1:
                    tamper_offset = off
                    lc_proc = probe
                    break
                if probe.returncode != 0 and fallback_hit is None:
                    fallback_hit = (off, probe)
            if tamper_offset is None and fallback_hit is not None:
                tamper_offset, lc_proc = fallback_hit
                tampered = bytearray(clean_bytes)
                tampered[tamper_offset] ^= 0xFF
                ol.write_bytes(bytes(tampered))
            self.assertIsNotNone(tamper_offset, "Expected leanchecker to reject at least one tampered .olean offset")
            self.assertIsNotNone(lc_proc)
            self.assertNotEqual(lc_proc.returncode, 0)

            p_bad = _run_cli("check-olean-policy", str(ol), "--no-compile", "--format", "json")
            self.assertEqual(p_bad.returncode, 1, p_bad.stdout + p_bad.stderr)
            self.assertNotIn("Traceback", p_bad.stdout + p_bad.stderr)
            j_bad = json.loads(p_bad.stdout)
            self.assertEqual(j_bad["verdict"], "REJECT")
            self.assertFalse(j_bad["sealed"])
            self.assertIsNone(j_bad["merkle_root_sha256"])
            self.assertIn(j_bad["primary_code"], ("REJECT_LEANCHECKER_REPLAY", "REJECT_POLICY_AUDIT_ERROR"))
            if j_bad["primary_code"] == "REJECT_LEANCHECKER_REPLAY":
                self.assertEqual(j_bad["leanchecker_rc"], lc_proc.returncode)

            # 3. Also verify --no-compile --no-seal fails closed
            p_bad_ns = _run_cli("check-olean-policy", str(ol), "--no-compile", "--no-seal", "--format", "json")
            self.assertEqual(p_bad_ns.returncode, 1, p_bad_ns.stdout + p_bad_ns.stderr)
            j_bad_ns = json.loads(p_bad_ns.stdout)
            self.assertEqual(j_bad_ns["verdict"], "REJECT")
            self.assertIn(j_bad_ns["primary_code"], ("REJECT_LEANCHECKER_REPLAY", "REJECT_POLICY_AUDIT_ERROR"))


    def test_09_live_multi_module_transitive_dependency_tamper_rejected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="pg_live_multi_") as td:
            proj = pathlib.Path(td)
            h_src = proj / "Helper.lean"
            h_ol = proj / "Helper.olean"
            t_src = proj / "Target.lean"
            t_ol = proj / "Target.olean"
            h_src.write_text(
                "set_option autoImplicit false" + chr(10) +
                "theorem helper_ok (n : Nat) : n + 0 = n := by rfl" + chr(10),
                encoding="utf-8",
            )
            t_src.write_text(
                "import Helper" + chr(10) +
                "set_option autoImplicit false" + chr(10) +
                "theorem target_ok (n : Nat) : n + 0 = n := helper_ok n" + chr(10),
                encoding="utf-8",
            )
            env = os.environ.copy()
            env["PATH"] = f"{pathlib.Path(LEAN_BIN).parent}{os.pathsep}{env.get('PATH', '')}"
            env["LEAN_PATH"] = str(proj) + (f"{os.pathsep}{env['LEAN_PATH']}" if env.get("LEAN_PATH") else "")
            r1 = subprocess.run(
                [LEAN_BIN, "--trust=0", "-DwarningAsError=true", "-R", str(proj), "-o", str(h_ol), str(h_src)],
                env=env, capture_output=True, text=True, check=False,
            )
            self.assertEqual(r1.returncode, 0, r1.stderr)
            r2 = subprocess.run(
                [LEAN_BIN, "--trust=0", "-DwarningAsError=true", "-R", str(proj), "-o", str(t_ol), str(t_src)],
                env=env, capture_output=True, text=True, check=False,
            )
            self.assertEqual(r2.returncode, 0, r2.stderr)

            p_ok = _run_cli("check-olean-policy", str(t_ol), "--no-compile", "--format", "json")
            self.assertEqual(p_ok.returncode, 0, p_ok.stdout + p_ok.stderr)
            j_ok = json.loads(p_ok.stdout)
            self.assertEqual(j_ok["verdict"], "ACCEPT")
            self.assertTrue(j_ok["sealed"])
            self.assertTrue(j_ok["kernel_replay_verified"])
            self.assertEqual(set(j_ok["kernel_replay_modules"]), {"Target", "Helper"})

            clean_h = h_ol.read_bytes()
            cand = [1024] + list(range(256, len(clean_h) - 64, 64)) + [64, 0]
            hit_off = None
            fallback = None
            for off in cand:
                if off >= len(clean_h):
                    continue
                buf = bytearray(clean_h)
                buf[off] ^= 0xFF
                h_ol.write_bytes(bytes(buf))
                probe = subprocess.run(
                    [LEANCHECKER_BIN, "Helper"],
                    env=env, capture_output=True, text=True, check=False,
                )
                if probe.returncode == 1:
                    hit_off = off
                    break
                if probe.returncode != 0 and fallback is None:
                    fallback = off
            if hit_off is None and fallback is not None:
                hit_off = fallback
                buf = bytearray(clean_h)
                buf[hit_off] ^= 0xFF
                h_ol.write_bytes(bytes(buf))
            self.assertIsNotNone(hit_off, "Expected leanchecker to reject tampered Helper.olean")

            p_bad = _run_cli("check-olean-policy", str(t_ol), "--no-compile", "--format", "json")
            self.assertEqual(p_bad.returncode, 1, p_bad.stdout + p_bad.stderr)
            j_bad = json.loads(p_bad.stdout)
            self.assertEqual(j_bad["verdict"], "REJECT")
            self.assertFalse(j_bad["sealed"])
            self.assertIsNone(j_bad["merkle_root_sha256"])
            self.assertIn(j_bad["primary_code"], ("REJECT_LEANCHECKER_REPLAY", "REJECT_POLICY_AUDIT_ERROR"))

            p_bad_ns = _run_cli("check-olean-policy", str(t_ol), "--no-compile", "--no-seal", "--format", "json")
            self.assertEqual(p_bad_ns.returncode, 1, p_bad_ns.stdout + p_bad_ns.stderr)
            j_bad_ns = json.loads(p_bad_ns.stdout)
            self.assertEqual(j_bad_ns["verdict"], "REJECT")
            self.assertIn(j_bad_ns["primary_code"], ("REJECT_LEANCHECKER_REPLAY", "REJECT_POLICY_AUDIT_ERROR"))


if __name__ == "__main__":
    unittest.main()
