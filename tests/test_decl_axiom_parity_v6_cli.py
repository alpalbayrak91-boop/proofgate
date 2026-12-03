#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Pytest suite for IS-AMAHOKA-2A91A7 (ProofGate DeclAxiomParityGate v6.0.0 CLI & D23-D28 Regression)."""
from __future__ import annotations

import json
import pathlib
import subprocess
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from proofgate.cli import main as cli_main, run_cli_self_test
from proofgate.decl_axiom_parity_v6_hardened_gate import (
    export_decl_axiom_parity_sarif_v210,
    run_self_test,
    verify_proof_decl_axiom_parity_v6,
)


class TestDeclAxiomParityV6CliIntegration(unittest.TestCase):
    def test_cli_self_test_includes_decl_axiom_parity_v6(self) -> None:
        rep = run_cli_self_test()
        self.assertTrue(rep["all_pass"])
        self.assertTrue(rep["checks"]["decl_axiom_parity_v6"])

    def test_cli_subcommand_self_test_json_sarif_junit(self) -> None:
        for fmt in ("json", "sarif", "junit"):
            proc = subprocess.run(
                [sys.executable, "-m", "proofgate.cli", "check-parity-v6", "--self-test", "--format", fmt],
                cwd=str(ROOT),
                capture_output=True,
                text=True,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertNotIn(chr(36), proc.stdout)
            if fmt == "json":
                data = json.loads(proc.stdout)
                self.assertEqual(data["verdict"], "ACCEPT")
                self.assertEqual(data["score_bps"], 20000)
                self.assertTrue(data["d23_to_d28_closed"])
            elif fmt == "sarif":
                data = json.loads(proc.stdout)
                self.assertEqual(data["version"], "2.1.0")
            else:
                self.assertIn("ProofGate.DeclAxiomParityV6", proc.stdout)

    def test_cli_live_file_audit_accept_and_d25_d28_reject(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            td_p = pathlib.Path(td)
            clean_lean = td_p / "CleanV6.lean"
            clean_ax = td_p / "CleanV6.axioms.txt"
            clean_lean.write_text(
                "set_option autoImplicit false\nnamespace D23.D27\ntheorem «α β» : True := trivial\nend D23.D27\n",
                encoding="utf-8",
            )
            clean_ax.write_text(
                "'D23.D27.«α β»' does not depend on any axioms\n",
                encoding="utf-8",
            )
            proc_ok = subprocess.run(
                [
                    sys.executable,
                    "-m",
                    "proofgate.cli",
                    "check-decl-axiom-parity-v6",
                    str(clean_lean),
                    "--axioms-file",
                    str(clean_ax),
                    "--expected",
                    "1",
                ],
                cwd=str(ROOT),
                capture_output=True,
                text=True,
            )
            self.assertEqual(proc_ok.returncode, 0, proc_ok.stderr)
            res_ok = json.loads(proc_ok.stdout)
            self.assertEqual(res_ok["verdict"], "ACCEPT")
            self.assertEqual(res_ok["score_bps"], 20000)

            bad_lean = td_p / "BadV6.lean"
            bad_lean.write_text(
                "set_option maxHeartbeats 0\nset_option autoImplicit true\ntheorem t_bad : True := trivial\n",
                encoding="utf-8",
            )
            bad_ax = td_p / "BadV6.axioms.txt"
            bad_ax.write_text("'t_bad' does not depend on any axioms\n", encoding="utf-8")
            proc_bad = subprocess.run(
                [
                    sys.executable,
                    "-m",
                    "proofgate.cli",
                    "decl-axiom-parity-v6",
                    str(bad_lean),
                    "--axioms-stdout",
                    str(bad_ax),
                    "--expected-count",
                    "1",
                ],
                cwd=str(ROOT),
                capture_output=True,
                text=True,
            )
            self.assertEqual(proc_bad.returncode, 1)
            res_bad = json.loads(proc_bad.stdout)
            self.assertEqual(res_bad["verdict"], "REJECT")
            self.assertEqual(res_bad["score_bps"], 4)

    def test_cli_missing_input_fails_closed(self) -> None:
        proc = subprocess.run(
            [sys.executable, "-m", "proofgate.cli", "check-parity-v6"],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
        )
        self.assertEqual(proc.returncode, 1)
        self.assertIn("REJECT_PARITY_V6_MISSING_INPUT", proc.stdout)

    def test_zero_chr36_currency_discipline(self) -> None:
        for rel in (
            "proofgate/decl_axiom_parity_v6_hardened_gate.py",
            "formal/ProofGateDeclAxiomParityV6Soundness.lean",
            "tests/test_decl_axiom_parity_v6_cli.py",
        ):
            txt = (ROOT / rel).read_text(encoding="utf-8")
            self.assertNotIn(chr(36), txt, f"Forbidden chr(36) in {rel}")


if __name__ == "__main__":
    unittest.main()
