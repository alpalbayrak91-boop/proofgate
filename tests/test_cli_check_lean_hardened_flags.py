# SPDX-License-Identifier: MIT
"""Unit tests verifying that proofgate check-lean imports and uses HARDENED_LEAN_CLI_FLAGS by default (EYLEM-7414)."""
from __future__ import annotations

from contextlib import redirect_stdout
import io
import json
import pathlib
import subprocess
import tempfile
import unittest
from unittest import mock

import proofgate
from proofgate import cli as pg_cli
from proofgate.cli import (
    DEFAULT_CHECK_LEAN_CLI_FLAGS,
    HARDENED_LEAN_CLI_FLAGS as CLI_HARDENED_LEAN_CLI_FLAGS,
    build_cli_parser,
    invoke_check_lean_compiler,
    main as cli_main,
)
from proofgate.lean_gate import (
    HARDENED_LEAN_CLI_FLAGS as GATE_HARDENED_LEAN_CLI_FLAGS,
    audit_lean_cli_flags,
    check_lean_source,
)
from proofgate.v134_setoption_guard import HARDENED_LEAN_CLI_FLAGS

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
EXPECTED_FLAGS = (
    "--trust=0",
    "-DwarningAsError=true",
    "-DautoImplicit=false",
    "-DrelaxedAutoImplicit=false",
    "-Dlinter.unusedVariables=true",
    "-DmaxHeartbeats=200000",
)


class TestCheckLeanHardenedCliFlags(unittest.TestCase):
    def test_01_hardened_lean_cli_flags_imported_and_bound_to_parser_default(self) -> None:
        self.assertEqual(HARDENED_LEAN_CLI_FLAGS, EXPECTED_FLAGS)
        self.assertIs(CLI_HARDENED_LEAN_CLI_FLAGS, HARDENED_LEAN_CLI_FLAGS)
        self.assertIs(DEFAULT_CHECK_LEAN_CLI_FLAGS, HARDENED_LEAN_CLI_FLAGS)
        self.assertIs(GATE_HARDENED_LEAN_CLI_FLAGS, HARDENED_LEAN_CLI_FLAGS)
        self.assertIs(proofgate.HARDENED_LEAN_CLI_FLAGS, HARDENED_LEAN_CLI_FLAGS)

        parser = build_cli_parser()
        parsed = parser.parse_args(["check-lean", "Sample.lean"])
        self.assertEqual(parsed.cmd, "check-lean")
        self.assertIs(parsed.lean_cli_flags, HARDENED_LEAN_CLI_FLAGS)
        self.assertEqual(tuple(parsed.lean_cli_flags), EXPECTED_FLAGS)

    def test_02_default_check_lean_call_passes_hardened_flags_and_emits_receipt(self) -> None:
        clean_src = (
            "set_option autoImplicit false\n"
            "theorem add_zero_eq (n : Nat) : n + 0 = n := rfl\n"
            "#print axioms add_zero_eq\n"
        )
        with tempfile.TemporaryDirectory() as td:
            lean_file = pathlib.Path(td) / "CleanDefault.lean"
            lean_file.write_text(clean_src, encoding="utf-8")

            with mock.patch.object(pg_cli, "check_lean_source", wraps=check_lean_source) as spy_gate:
                buf = io.StringIO()
                with redirect_stdout(buf):
                    rc = cli_main(["check-lean", str(lean_file)])

            self.assertEqual(rc, 0)
            spy_gate.assert_called_once()
            _, call_kwargs = spy_gate.call_args
            self.assertEqual(call_kwargs["lean_cli_flags"], HARDENED_LEAN_CLI_FLAGS)
            self.assertTrue(call_kwargs["check_v134_setoption"])

            payload = json.loads(buf.getvalue())
            self.assertEqual(payload["verdict"], "ACCEPT")
            self.assertEqual(payload["lean_cli_flags"], list(HARDENED_LEAN_CLI_FLAGS))
            self.assertEqual(
                payload["hardened_lean_cmd"],
                ["lean", *HARDENED_LEAN_CLI_FLAGS, str(lean_file)],
            )

    def test_03_check_lean_compile_invokes_subprocess_with_default_hardened_flags(self) -> None:
        clean_src = (
            "set_option autoImplicit false\n"
            "theorem refl_nat (n : Nat) : n = n := rfl\n"
            "#print axioms refl_nat\n"
        )
        completed = subprocess.CompletedProcess(
            args=["lean"],
            returncode=0,
            stdout="'refl_nat' does not depend on any axioms\n",
            stderr="",
        )
        with tempfile.TemporaryDirectory() as td:
            lean_file = pathlib.Path(td) / "CompileDefault.lean"
            lean_file.write_text(clean_src, encoding="utf-8")

            with mock.patch.object(pg_cli.shutil, "which", return_value="/usr/local/bin/lean"):
                with mock.patch.object(pg_cli.subprocess, "run", return_value=completed) as mock_run:
                    buf = io.StringIO()
                    with redirect_stdout(buf):
                        rc = cli_main(["check-lean", str(lean_file), "--compile"])

            self.assertEqual(rc, 0)
            mock_run.assert_called_once()
            invoked_cmd = mock_run.call_args[0][0]
            self.assertEqual(
                invoked_cmd,
                ["/usr/local/bin/lean", *HARDENED_LEAN_CLI_FLAGS, str(lean_file)],
            )
            payload = json.loads(buf.getvalue())
            self.assertEqual(payload["verdict"], "ACCEPT")
            self.assertEqual(payload["compiler_audit"]["verdict"], "ACCEPT")
            self.assertEqual(payload["compiler_audit"]["lean_cli_flags"], list(HARDENED_LEAN_CLI_FLAGS))
            self.assertEqual(
                payload["compiler_audit"]["cmd"],
                ["lean", *HARDENED_LEAN_CLI_FLAGS, str(lean_file)],
            )

            # Also verify compiler failure propagates REJECT_LEAN_COMPILE cleanly
            failed_proc = subprocess.CompletedProcess(
                args=["lean"],
                returncode=1,
                stdout="",
                stderr="CompileDefault.lean:2:0: error: type mismatch\n",
            )
            with mock.patch.object(pg_cli.subprocess, "run", return_value=failed_proc):
                rep_fail = invoke_check_lean_compiler(lean_file, lean_bin="lean")
            self.assertEqual(rep_fail["verdict"], "REJECT")
            self.assertEqual(rep_fail["primary_code"], "REJECT_LEAN_COMPILE")
            self.assertEqual(rep_fail["cmd"], ["lean", *HARDENED_LEAN_CLI_FLAGS, str(lean_file)])

    def test_04_weakened_or_cleared_cli_flags_rejected_by_default_and_sarif_clean(self) -> None:
        self.assertEqual(audit_lean_cli_flags(HARDENED_LEAN_CLI_FLAGS), [])
        # Tightening maxHeartbeats (100000 <= 200000) remains valid
        tightened = (*HARDENED_LEAN_CLI_FLAGS[:-1], "-DmaxHeartbeats=100000")
        self.assertEqual(audit_lean_cli_flags(tightened), [])

        # Appending a weakening override after HARDENED_LEAN_CLI_FLAGS must fail closed
        for bad_flags in (
            (),
            HARDENED_LEAN_CLI_FLAGS[1:],  # missing --trust=0
            ("--trust=1", *HARDENED_LEAN_CLI_FLAGS[1:]),
            (*HARDENED_LEAN_CLI_FLAGS, "-DwarningAsError=false"),
            (*HARDENED_LEAN_CLI_FLAGS, "-DautoImplicit=true"),
            (*HARDENED_LEAN_CLI_FLAGS, "-DrelaxedAutoImplicit=true"),
            (*HARDENED_LEAN_CLI_FLAGS, "-Dlinter.unusedVariables=false"),
            (*HARDENED_LEAN_CLI_FLAGS, "-DmaxHeartbeats=0"),
            (*HARDENED_LEAN_CLI_FLAGS, "-DmaxHeartbeats=500000"),
            (*HARDENED_LEAN_CLI_FLAGS, "-Ddebug.skipKernelTC=true"),
            (*HARDENED_LEAN_CLI_FLAGS, "-Dweak.warningAsError=false"),
        ):
            issues = audit_lean_cli_flags(bad_flags)
            self.assertGreaterEqual(len(issues), 1, f"Expected rejection for {bad_flags!r}")

        clean_src = (
            "set_option autoImplicit false\n"
            "theorem clean_t (n : Nat) : n + 0 = n := rfl\n"
            "#print axioms clean_t\n"
        )
        with tempfile.TemporaryDirectory() as td:
            tdir = pathlib.Path(td)
            lean_file = tdir / "FlagOverride.lean"
            lean_file.write_text(clean_src, encoding="utf-8")
            sarif_file = tdir / "flag_override.sarif"

            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = cli_main([
                    "check-lean",
                    str(lean_file),
                    "--clear-lean-cli-flags",
                    "--sarif-out",
                    str(sarif_file),
                ])
            self.assertEqual(rc, 1)
            payload = json.loads(buf.getvalue())
            self.assertEqual(payload["verdict"], "REJECT")
            self.assertIn("REJECT_WEAKENED_LEAN_CLI_FLAGS", payload["violations"])
            self.assertEqual(payload["lean_cli_flags"], [])

            sarif_txt = sarif_file.read_text(encoding="utf-8")
            sarif_doc = json.loads(sarif_txt)
            self.assertIn(chr(36) + "schema", sarif_doc)
            self.assertNotIn("sarif_schema_uri", sarif_doc)
            rule_ids = {r["ruleId"] for r in sarif_doc["runs"][0]["results"]}
            self.assertIn("PG-LEAN-014", rule_ids)

            # Explicit repeatable --lean-cli-flag with tightened maxHeartbeats passes
            tight_args = ["check-lean", str(lean_file)] + [f"--lean-cli-flag={f}" for f in tightened]
            buf_ok = io.StringIO()
            with redirect_stdout(buf_ok):
                rc_ok = cli_main(tight_args)
            self.assertEqual(rc_ok, 0)
            self.assertEqual(json.loads(buf_ok.getvalue())["lean_cli_flags"], list(tightened))

            # --no-v134-setoption opts out when explicitly requested
            buf_opt = io.StringIO()
            with redirect_stdout(buf_opt):
                rc_opt = cli_main(["check-lean", str(lean_file), "--clear-lean-cli-flags", "--no-v134-setoption"])
            self.assertEqual(rc_opt, 0)

    def test_05_zero_chr36_and_no_host_path_leak_in_touched_modules(self) -> None:
        forbidden_host = "/" + "home" + "/" + "alp"
        for rel in (
            "proofgate/__init__.py",
            "proofgate/cli.py",
            "proofgate/lean_gate.py",
            "proofgate/sarif_export.py",
            "proofgate/v134_setoption_guard.py",
            "tests/test_cli_check_lean_hardened_flags.py",
        ):
            p = REPO_ROOT / rel
            raw = p.read_text(encoding="utf-8")
            self.assertEqual(raw.count(chr(36)), 0, rel)
            self.assertNotIn(forbidden_host, raw, rel)


if __name__ == "__main__":
    unittest.main()
