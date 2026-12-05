# SPDX-FileCopyrightText: 2026 AlpLab Contributors
# SPDX-License-Identifier: MIT
"""Unit and live Lean 4.36.0 integration tests for check-lean-v3 CLI flag audit, --compile, and Action parity."""
from __future__ import annotations

from contextlib import redirect_stdout
import io
import json
import os
import pathlib
import shutil
import subprocess
import tempfile
import unittest
from unittest import mock

from proofgate import action_runner, cli as pg_cli
from proofgate.cli import (
    HARDENED_LEAN_CLI_FLAGS,
    build_cli_parser,
    main as cli_main,
)
from proofgate.lean_deadend_scanner import scan_lean_text
from proofgate.lean_v3_hardened_gate import check_lean_source_v3

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
FORMAL_SOUNDNESS_REL = "formal/ProofGateCheckLeanV3CompileCliParitySoundness.lean"


class TestCheckLeanV3CompileCliFlagsParity(unittest.TestCase):
    def test_01_parser_defaults_and_self_test_bind_hardened_flags_on_v3_and_alias(self) -> None:
        parser = build_cli_parser()
        for subcmd in ("check-lean-v3", "lean-v3"):
            parsed = parser.parse_args([subcmd, "Sample.lean"])
            self.assertEqual(parsed.cmd, subcmd)
            self.assertIs(parsed.lean_cli_flags, HARDENED_LEAN_CLI_FLAGS)
            self.assertFalse(parsed.compile)
            self.assertFalse(parsed.disallow_strictening)
            self.assertIsNone(parsed.lean_bin)

        buf = io.StringIO()
        with redirect_stdout(buf):
            rc_st = cli_main(["--self-test"])
        self.assertEqual(rc_st, 0)
        st = json.loads(buf.getvalue())
        self.assertTrue(st["checks"]["v134_setoption_guard"])

    def test_02_check_lean_source_v3_enforces_cli_flag_audit_and_disallow_strictening(self) -> None:
        clean_src = (
            "set_option autoImplicit false\n"
            "theorem refl_zero (n : Nat) : n + 0 = n := Nat.add_zero n\n"
            "#print axioms refl_zero\n"
        )
        ok_res = check_lean_source_v3(clean_src)
        self.assertEqual(ok_res.verdict, "ACCEPT")
        self.assertEqual(ok_res.lean_cli_flags, HARDENED_LEAN_CLI_FLAGS)
        self.assertEqual(ok_res.to_dict()["lean_cli_flags"], list(HARDENED_LEAN_CLI_FLAGS))

        for bad_flags in (
            (),
            ("--trust=1", *HARDENED_LEAN_CLI_FLAGS[1:]),
            (*HARDENED_LEAN_CLI_FLAGS, "-DwarningAsError=false"),
            (*HARDENED_LEAN_CLI_FLAGS, "-DmaxHeartbeats=0"),
            (*HARDENED_LEAN_CLI_FLAGS, "-DmaxHeartbeats=500000"),
            (*HARDENED_LEAN_CLI_FLAGS, "-Ddebug.skipKernelTC=true"),
        ):
            bad_res = check_lean_source_v3(clean_src, lean_cli_flags=bad_flags)
            self.assertEqual(bad_res.verdict, "REJECT")
            self.assertIn("REJECT_WEAKENED_LEAN_CLI_FLAGS", bad_res.violations)
            self.assertEqual(bad_res.gate_bps, -27200)

        strict_rej = check_lean_source_v3(clean_src, v134_allow_strictening=False)
        self.assertEqual(strict_rej.verdict, "REJECT")
        self.assertIn("REJECT_OPTION_OVERRIDE_BYPASS", strict_rej.violations)
        self.assertEqual(strict_rej.gate_bps, -27200)

    def test_03_weakened_cli_flags_emit_sarif_and_halt_before_compiler_subprocess(self) -> None:
        clean_src = (
            "set_option autoImplicit false\n"
            "theorem id_nat (n : Nat) : n = n := rfl\n"
            "#print axioms id_nat\n"
        )
        with tempfile.TemporaryDirectory() as td:
            tdir = pathlib.Path(td)
            lean_file = tdir / "WeakenedCompile.lean"
            lean_file.write_text(clean_src, encoding="utf-8")
            sarif_file = tdir / "weakened_v3.sarif"

            with mock.patch.object(pg_cli.subprocess, "run") as mock_run:
                buf = io.StringIO()
                with redirect_stdout(buf):
                    rc = cli_main([
                        "check-lean-v3",
                        str(lean_file),
                        "--clear-lean-cli-flags",
                        "--compile",
                        "--sarif-out",
                        str(sarif_file),
                    ])
            self.assertEqual(rc, 1)
            mock_run.assert_not_called()

            payload = json.loads(buf.getvalue())
            self.assertEqual(payload["verdict"], "REJECT")
            self.assertIn("REJECT_WEAKENED_LEAN_CLI_FLAGS", payload["violations"])
            self.assertEqual(payload["gate_bps"], -27200)
            self.assertEqual(payload["lean_cli_flags"], [])
            self.assertTrue(payload["compiler_audit"]["halted_precompile"])
            self.assertIsNone(payload["compiler_audit"]["exit_code"])

            sarif_txt = sarif_file.read_text(encoding="utf-8")
            self.assertEqual(sarif_txt.count(chr(36)), 0)
            sarif_doc = json.loads(sarif_txt)
            rule_ids = {r["ruleId"] for r in sarif_doc["runs"][0]["results"]}
            self.assertIn("PG-LEAN-014", rule_ids)

    def test_04_check_lean_v3_compile_subprocess_accept_and_reject_propagation(self) -> None:
        clean_src = (
            "set_option autoImplicit false\n"
            "theorem add_zero_v3 (n : Nat) : n + 0 = n := Nat.add_zero n\n"
            "#print axioms add_zero_v3\n"
        )
        tightened = (*HARDENED_LEAN_CLI_FLAGS[:-1], "-DmaxHeartbeats=120000")
        ok_proc = subprocess.CompletedProcess(
            args=["lean"],
            returncode=0,
            stdout="'add_zero_v3' does not depend on any axioms\n",
            stderr="",
        )
        fail_proc = subprocess.CompletedProcess(
            args=["lean"],
            returncode=1,
            stdout="",
            stderr="CompileV3.lean:2:0: error: type mismatch\n",
        )
        with tempfile.TemporaryDirectory() as td:
            lean_file = pathlib.Path(td) / "CompileV3.lean"
            lean_file.write_text(clean_src, encoding="utf-8")

            cli_args = ["lean-v3", str(lean_file), "--strict", "--compile"] + [
                f"--lean-cli-flag={flag}" for flag in tightened
            ]
            with mock.patch.object(pg_cli.shutil, "which", return_value="/usr/local/bin/lean"):
                with mock.patch.object(pg_cli.subprocess, "run", return_value=ok_proc) as mock_ok:
                    buf_ok = io.StringIO()
                    with redirect_stdout(buf_ok):
                        rc_ok = cli_main(cli_args)
            self.assertEqual(rc_ok, 0)
            mock_ok.assert_called_once()
            self.assertEqual(
                mock_ok.call_args[0][0],
                ["/usr/local/bin/lean", *tightened, str(lean_file)],
            )
            payload_ok = json.loads(buf_ok.getvalue())
            self.assertEqual(payload_ok["verdict"], "ACCEPT")
            self.assertEqual(payload_ok["gate_bps"], 65400)
            self.assertEqual(payload_ok["lean_cli_flags"], list(tightened))
            self.assertEqual(payload_ok["compiler_audit"]["verdict"], "ACCEPT")

            with mock.patch.object(pg_cli.shutil, "which", return_value="/usr/local/bin/lean"):
                with mock.patch.object(pg_cli.subprocess, "run", return_value=fail_proc):
                    buf_bad = io.StringIO()
                    with redirect_stdout(buf_bad):
                        rc_bad = cli_main(["check-lean-v3", str(lean_file), "--compile"])
            self.assertEqual(rc_bad, 1)
            payload_bad = json.loads(buf_bad.getvalue())
            self.assertEqual(payload_bad["verdict"], "REJECT")
            self.assertEqual(payload_bad["primary_code"], "REJECT_LEAN_COMPILE")
            self.assertIn("REJECT_LEAN_COMPILE", payload_bad["violations"])
            self.assertLessEqual(payload_bad["gate_bps"], -27200)

    def test_05_action_runner_propagates_strict_for_check_lean_v3(self) -> None:
        partial_print_src = (
            "theorem t_one (n : Nat) : n + 0 = n := Nat.add_zero n\n"
            "theorem t_two (n : Nat) : 0 + n = n := Nat.zero_add n\n"
            "#print axioms t_one\n"
        )
        with tempfile.TemporaryDirectory() as td:
            lean_file = pathlib.Path(td) / "PartialPrint.lean"
            lean_file.write_text(partial_print_src, encoding="utf-8")

            env_non_strict = {
                "INPUT_MODE": "check-lean-v3",
                "INPUT_TARGET": str(lean_file),
                "INPUT_STRICT": "false",
                "INPUT_FORMAT": "json",
            }
            with mock.patch.dict(os.environ, env_non_strict, clear=False):
                buf_ns = io.StringIO()
                with redirect_stdout(buf_ns):
                    rc_ns = action_runner.run_from_env()
            self.assertEqual(rc_ns, 0)

            env_strict = {
                "INPUT_MODE": "check-lean-v3",
                "INPUT_TARGET": str(lean_file),
                "INPUT_STRICT": "true",
                "INPUT_FORMAT": "json",
            }
            with mock.patch.dict(os.environ, env_strict, clear=False):
                buf_st = io.StringIO()
                with redirect_stdout(buf_st):
                    rc_st = action_runner.run_from_env()
            self.assertEqual(rc_st, 1)
            st_payload = json.loads(buf_st.getvalue())
            self.assertEqual(st_payload["verdict"], "REJECT")
            self.assertIn("REJECT_LOW_PRINT_AXIOMS_COVERAGE", st_payload["violations"])

    def test_06_formal_soundness_lean_deadend_clean_and_live_compile(self) -> None:
        lean_path = REPO_ROOT / FORMAL_SOUNDNESS_REL
        self.assertTrue(lean_path.is_file(), f"Missing {FORMAL_SOUNDNESS_REL}")
        raw = lean_path.read_text(encoding="utf-8")
        self.assertEqual(raw.count(chr(36)), 0)

        findings = scan_lean_text(raw, file_label=FORMAL_SOUNDNESS_REL)
        self.assertEqual(findings, [], f"Deadend scanner flagged findings: {findings}")

        lean_bin = shutil.which("lean")
        if lean_bin is None:
            home_lean = pathlib.Path.home() / ".elan" / "bin" / "lean"
            if home_lean.is_file():
                lean_bin = str(home_lean)

        cli_cmd = [
            "check-lean-v3",
            str(lean_path),
            "--strict",
            "--g30-polarity-junk",
        ]
        if lean_bin is not None:
            cli_cmd.extend(["--compile", "--lean-bin", lean_bin])

        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = cli_main(cli_cmd)
        self.assertEqual(rc, 0, buf.getvalue())
        payload = json.loads(buf.getvalue())
        self.assertEqual(payload["verdict"], "ACCEPT")
        self.assertEqual(payload["theorem_count"], 21)
        self.assertEqual(payload["cov_bps"], 10000)
        self.assertEqual(payload["gate_bps"], 65400)
        if lean_bin is not None:
            self.assertEqual(payload["compiler_audit"]["verdict"], "ACCEPT")
            self.assertEqual(payload["compiler_audit"]["exit_code"], 0)

    def test_07_zero_chr36_and_zero_host_path_leak_on_touched_files(self) -> None:
        forbidden_host = "/" + "home" + "/" + "alp"
        for rel in (
            "proofgate/lean_v3_hardened_gate.py",
            "proofgate/cli.py",
            "proofgate/action_runner.py",
            FORMAL_SOUNDNESS_REL,
            "tests/test_check_lean_v3_compile_cli_flags.py",
        ):
            txt = (REPO_ROOT / rel).read_text(encoding="utf-8")
            self.assertEqual(txt.count(chr(36)), 0, rel)
            self.assertNotIn(forbidden_host, txt, rel)


if __name__ == "__main__":
    unittest.main()
