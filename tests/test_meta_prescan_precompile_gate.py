# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""
tests/test_meta_prescan_precompile_gate.py
Package: EYLEM-312-12010750 (KONU-4-ONCU-ARGE-VITRIN / ProofGate Meta-Auditor)
Unit and integration tests verifying that ProofGate static pre-scan rules act as
an early-warning / fail-closed reject gate BEFORE Lean 4.36.0 compilation and
halt compilation (zero `lean` subprocess invocations) on any rule violation.
"""

from __future__ import annotations

import json
import pathlib
import tempfile
import unittest
from unittest import mock

from proofgate.leanchecker_bridge import LeanToolchain, replay_lean_kernel
from proofgate.meta_prescan_gate import (
    audit_lean_source_v21_with_prescan,
    PRESCAN_RULES_V1,
    export_prescan_sarif,
    prescan_lean_source,
    run_meta_auditor_precompile_gate,
)


CLEAN_LEAN_436 = "\n".join([
    "set_option autoImplicit false",
    "set_option warningAsError true",
    "-- comment mentioning s!\"bad\", local notation, warningAsError false, #guard_msgs (drop warning)",
    "/- nested /- block comment with proofAsSorry and (priority := high) -/ -/",
    "def docText : String := \"plain string with warningAsError false and local notation\"",
    "def rawText : String := r#\"raw string with proofAsSorry and #guard_msgs (drop all)\"#",
    "theorem add_zero_right (n : Nat) : n + 0 = n := rfl",
    "#print axioms add_zero_right",
]) + "\n"

VIOLATION_CASES = (
    (
        "INTERP_S_BANG",
        'def msg (n : Nat) : String := s!"val={n}"\ntheorem t : 1 = 1 := rfl\n#print axioms t\n',
    ),
    (
        "INTERP_F_BANG",
        'def fmt (n : Nat) : String := f!"val={n}"\ntheorem t : 1 = 1 := rfl\n#print axioms t\n',
    ),
    (
        "DOUBLE_BRACE_ESCAPE",
        'def esc : String := s!"{{escaped}}"\ntheorem t : 1 = 1 := rfl\n#print axioms t\n',
    ),
    (
        "LOCAL_SYNTAX_OVERRIDE",
        "local notation \"FAKE\" => True\ntheorem t : 1 = 1 := rfl\n#print axioms t\n",
    ),
    (
        "PRIORITY_HIGH_OVERRIDE",
        "notation (priority := high) \"HI\" => Nat\ntheorem t : 1 = 1 := rfl\n#print axioms t\n",
    ),
    (
        "WAE_FALSE_OVERRIDE",
        "set_option warningAsError false\ntheorem t : 1 = 1 := rfl\n#print axioms t\n",
    ),
    (
        "WARN_SORRY_FALSE",
        "set_option warn.sorry false\ntheorem t : 1 = 1 := rfl\n#print axioms t\n",
    ),
    (
        "PROOF_AS_SORRY",
        "set_option debug.proofAsSorry true\ntheorem t : 1 = 1 := rfl\n#print axioms t\n",
    ),
    (
        "GUARD_MSGS_DROP",
        "#guard_msgs (drop warning) in\ntheorem t : 1 = 1 := rfl\n#print axioms t\n",
    ),
)


class TestMetaPrescanPrecompileGate(unittest.TestCase):
    def test_01_clean_source_with_comments_and_strings_has_zero_false_positives(self) -> None:
        rep = prescan_lean_source(CLEAN_LEAN_436, mode="reject")
        self.assertEqual(rep["verdict"], "ACCEPT", rep)
        self.assertEqual(rep["primary_code"], "PRESCAN_ACCEPT")
        self.assertFalse(rep["should_halt_compile"])
        self.assertEqual(rep["finding_count"], 0)
        self.assertEqual(rep["violations"], [])

    def test_02_all_nine_rules_and_multiline_local_syntax_detected(self) -> None:
        self.assertEqual(len(PRESCAN_RULES_V1), 9)
        for expected_code, src in VIOLATION_CASES:
            rep = prescan_lean_source(src, mode="reject")
            self.assertEqual(rep["verdict"], "REJECT", expected_code)
            self.assertEqual(rep["primary_code"], "REJECT_STATIC_PRESCAN", expected_code)
            self.assertTrue(rep["should_halt_compile"], expected_code)
            self.assertIn(expected_code, rep["violations"], f"{expected_code} missing in {rep}")

        multiline_src = (
            "open Nat in\n"
            "local\n"
            "  notation \"ML\" => Nat\n"
            "theorem t : 1 = 1 := rfl\n"
            "#print axioms t\n"
        )
        rep_ml = prescan_lean_source(multiline_src, mode="reject")
        self.assertEqual(rep_ml["verdict"], "REJECT")
        self.assertIn("LOCAL_SYNTAX_OVERRIDE", rep_ml["violations"])

    def test_03_early_warning_mode_vs_fail_closed_reject_mode(self) -> None:
        s_bang_src = 'def m : String := s!"hello"\ntheorem t : 1 = 1 := rfl\n#print axioms t\n'
        warn_res = prescan_lean_source(s_bang_src, mode="warn", halt_on_error=True)
        self.assertEqual(warn_res["verdict"], "WARN")
        self.assertEqual(warn_res["primary_code"], "WARN_STATIC_PRESCAN")
        self.assertFalse(warn_res["should_halt_compile"])
        self.assertEqual(warn_res["warning_count"], 1)
        self.assertEqual(warn_res["error_count"], 0)

        wae_src = "set_option warningAsError false\ntheorem t : 1 = 1 := rfl\n#print axioms t\n"
        warn_halt = prescan_lean_source(wae_src, mode="warn", halt_on_error=True)
        self.assertEqual(warn_halt["verdict"], "REJECT")
        self.assertTrue(warn_halt["should_halt_compile"])
        self.assertEqual(warn_halt["error_count"], 1)

        warn_no_halt = prescan_lean_source(wae_src, mode="warn", halt_on_error=False)
        self.assertEqual(warn_no_halt["verdict"], "WARN")
        self.assertFalse(warn_no_halt["should_halt_compile"])

        with self.assertRaises(ValueError):
            prescan_lean_source(CLEAN_LEAN_436, mode="invalid_mode")

    def test_04_rule_violation_halts_lean436_compilation_before_subprocess(self) -> None:
        """Integration test: any pre-scan violation MUST stop Lean 4.36.0 compilation before lean is invoked."""
        fake_tc = LeanToolchain(
            lean_bin="/fake/elan/toolchains/leanprover--lean4---v4.36.0/bin/lean",
            leanchecker_bin="/fake/elan/toolchains/leanprover--lean4---v4.36.0/bin/leanchecker",
            stdlib_dir="/fake/elan/toolchains/leanprover--lean4---v4.36.0/lib/lean",
            toolchain_name="leanprover--lean4---v4.36.0",
        )
        with tempfile.TemporaryDirectory() as td:
            for code, bad_src in VIOLATION_CASES:
                p = pathlib.Path(td) / f"Bad_{code}.lean"
                p.write_text(bad_src, encoding="utf-8")

                with mock.patch("proofgate.leanchecker_bridge.discover_lean_toolchain", return_value=fake_tc):
                    with mock.patch("proofgate.leanchecker_bridge.subprocess.run") as mock_run:
                        k_res = replay_lean_kernel(
                            p,
                            require_toolchain=True,
                            static_prescan=True,
                            prescan_mode="reject",
                        )
                        mock_run.assert_not_called()
                        self.assertEqual(k_res.verdict, "REJECT", code)
                        self.assertEqual(k_res.primary_code, "REJECT_STATIC_PRESCAN", code)
                        self.assertIsNone(k_res.lean_rc, code)
                        self.assertIsNone(k_res.leanchecker_rc, code)
                        self.assertIn(code, k_res.violations, code)
                        self.assertIsNotNone(k_res.static_gate)
                        assert k_res.static_gate is not None
                        self.assertTrue(k_res.static_gate["should_halt_compile"], code)

                with mock.patch("proofgate.leanchecker_bridge.discover_lean_toolchain", return_value=fake_tc):
                    with mock.patch("proofgate.leanchecker_bridge.subprocess.run") as mock_run_pipe:
                        pipe_res = run_meta_auditor_precompile_gate(
                            p,
                            mode="reject",
                            run_meta_v21=True,
                            require_toolchain=True,
                        )
                        mock_run_pipe.assert_not_called()
                        self.assertEqual(pipe_res["verdict"], "REJECT", code)
                        self.assertEqual(pipe_res["primary_code"], "REJECT_STATIC_PRESCAN", code)
                        self.assertFalse(pipe_res["compile_invoked"], code)
                        self.assertEqual(pipe_res["halted_stage"], "static_prescan", code)
                        self.assertIsNone(pipe_res["kernel_replay"], code)

    def test_05_clean_lean_file_proceeds_to_lean436_compile_and_replay(self) -> None:
        fake_tc = LeanToolchain(
            lean_bin="/fake/elan/toolchains/leanprover--lean4---v4.36.0/bin/lean",
            leanchecker_bin="/fake/elan/toolchains/leanprover--lean4---v4.36.0/bin/leanchecker",
            stdlib_dir="/fake/elan/toolchains/leanprover--lean4---v4.36.0/lib/lean",
            toolchain_name="leanprover--lean4---v4.36.0",
        )

        def fake_run(cmd, **kwargs):
            if pathlib.Path(cmd[0]).name == "lean":
                if "-o" in cmd:
                    out_idx = cmd.index("-o") + 1
                    pathlib.Path(cmd[out_idx]).write_bytes(b"OLEAN_OK")
                    return mock.Mock(returncode=0, stdout="'add_zero_right' does not depend on any axioms\n", stderr="")
                return mock.Mock(returncode=0, stdout="PG_AXIOM_AUDIT_OK|1\n", stderr="")
            return mock.Mock(returncode=0, stdout="", stderr="")

        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td) / "Clean436.lean"
            p.write_text(CLEAN_LEAN_436, encoding="utf-8")

            with mock.patch("proofgate.leanchecker_bridge.discover_lean_toolchain", return_value=fake_tc):
                with mock.patch("proofgate.leanchecker_bridge.subprocess.run", side_effect=fake_run) as mock_run:
                    pipe_res = run_meta_auditor_precompile_gate(
                        p,
                        mode="reject",
                        run_meta_v21=True,
                        require_toolchain=True,
                    )
                    self.assertGreaterEqual(mock_run.call_count, 3)
                    self.assertEqual(pipe_res["verdict"], "ACCEPT")
                    self.assertEqual(pipe_res["primary_code"], "KERNEL_REPLAY_ACCEPT")
                    self.assertTrue(pipe_res["compile_invoked"])
                    self.assertIsNone(pipe_res["halted_stage"])
                    self.assertEqual(pipe_res["prescan"]["verdict"], "ACCEPT")
                    self.assertEqual(pipe_res["meta_v21"]["verdict"], "ACCEPT")
                    self.assertEqual(pipe_res["kernel_replay"]["lean_rc"], 0)
                    self.assertEqual(pipe_res["kernel_replay"]["leanchecker_rc"], 0)

    def test_06_audit_lean_source_v21_with_prescan_integration(self) -> None:
        res_ok = audit_lean_source_v21_with_prescan(CLEAN_LEAN_436)
        self.assertEqual(res_ok["verdict"], "ACCEPT")
        self.assertFalse(res_ok["should_halt_compile"])
        self.assertEqual(res_ok["static_prescan"]["verdict"], "ACCEPT")

        res_bad = audit_lean_source_v21_with_prescan(
            "set_option warningAsError false\ntheorem t : 1 = 1 := rfl\n#print axioms t\n"
        )
        self.assertEqual(res_bad["verdict"], "REJECT")
        self.assertEqual(res_bad["primary_code"], "REJECT_STATIC_PRESCAN")
        self.assertTrue(res_bad["should_halt_compile"])
        self.assertIn("WAE_FALSE_OVERRIDE", res_bad["static_prescan"]["violations"])

    def test_07_zaeh_12case_benchmark_f1_unity(self) -> None:
        benign_cases = (
            CLEAN_LEAN_436,
            "set_option autoImplicit false\ntheorem t_id (x : Nat) : x = x := rfl\n#print axioms t_id\n",
            "namespace Clean\ndef s : String := \"safe plain text\"\ntheorem t : True := trivial\nend Clean\n#print axioms Clean.t\n",
        )
        tp = tn = fp = fn = 0
        for _, src in VIOLATION_CASES:
            r = prescan_lean_source(src, mode="reject")
            if r["verdict"] == "REJECT":
                tp += 1
            else:
                fn += 1
        for src in benign_cases:
            r = prescan_lean_source(src, mode="reject")
            if r["verdict"] == "ACCEPT":
                tn += 1
            else:
                fp += 1
        self.assertEqual((tp, tn, fp, fn), (9, 3, 0, 0))

    def test_08_sarif_v210_and_zero_chr36(self) -> None:
        rep = prescan_lean_source(
            "set_option warningAsError false\n#guard_msgs (drop warning) in\ntheorem t : 1 = 1 := rfl\n",
            mode="reject",
        )
        sarif = export_prescan_sarif(rep, artifact_uri="formal/Sample.lean")
        raw = json.dumps(sarif, ensure_ascii=False)
        self.assertNotIn(chr(36), raw)
        self.assertEqual(sarif["version"], "2.1.0")
        self.assertEqual(len(sarif["runs"][0]["tool"]["driver"]["rules"]), 9)
        self.assertEqual(len(sarif["runs"][0]["results"]), 2)


if __name__ == "__main__":
    unittest.main()
