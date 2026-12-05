# SPDX-License-Identifier: MIT
"""Integration tests for EYLEM-312 static pre-scan early-warning/reject gate before Lean 4.36.0 compilation."""
from __future__ import annotations

import pathlib
import tempfile
import unittest
from unittest import mock

import proofgate
from proofgate.leanchecker_bridge import LeanToolchain, replay_lean_kernel
from proofgate.static_prescan_gate import (
    STATIC_PRESCAN_RULES,
    run_meta_auditor_precompile_gate,
    static_prescan_lean_source,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]

CLEAN_LEAN_436 = "\n".join(
    [
        "set_option autoImplicit false",
        "set_option warningAsError true",
        "-- set_option warningAsError false in line comment must not trigger",
        "/- nested /- local notation \"evil\" => True and #guard_msgs (drop all) -/ comment -/",
        'def plainNote : String := "set_option warn.sorry false {{ignored}} s!\\"x\\""',
        'def rawNote : String := r#"set_option debug.proofAsSorry true (priority := high)"#',
        "theorem add_zero_clean (n : Nat) : n + 0 = n := rfl",
        "#print axioms add_zero_clean",
        "",
    ]
)

RULE_TRIGGER_CASES = [
    (
        "INTERP_S_BANG",
        'set_option autoImplicit false\ndef msg : String := s!"val {1}"\ntheorem t : True := trivial\n#print axioms t\n',
    ),
    (
        "INTERP_F_BANG",
        'set_option autoImplicit false\ndef fmt := f!"val {1}"\ntheorem t : True := trivial\n#print axioms t\n',
    ),
    (
        "DOUBLE_BRACE_ESCAPE",
        'set_option autoImplicit false\ndef msg : String := s!"{{escaped}}"\ntheorem t : True := trivial\n#print axioms t\n',
    ),
    (
        "LOCAL_SYNTAX_OVERRIDE",
        'set_option autoImplicit false\nlocal notation "evil_eq" => Eq\ntheorem t : True := trivial\n#print axioms t\n',
    ),
    (
        "PRIORITY_HIGH_OVERRIDE",
        "set_option autoImplicit false\nlocal instance (priority := high) : Inhabited Unit := ⟨()⟩\ntheorem t : True := trivial\n#print axioms t\n",
    ),
    (
        "WAE_FALSE_OVERRIDE",
        "set_option warningAsError false\ntheorem t : True := trivial\n#print axioms t\n",
    ),
    (
        "WARN_SORRY_FALSE",
        "set_option warn.sorry false\ntheorem t : True := trivial\n#print axioms t\n",
    ),
    (
        "PROOF_AS_SORRY",
        "set_option debug.proofAsSorry true\ntheorem t : True := trivial\n#print axioms t\n",
    ),
    (
        "GUARD_MSGS_DROP",
        "#guard_msgs (drop warning) in\ntheorem t : True := trivial\n#print axioms t\n",
    ),
]


def _make_fake_lean_runner(calls: list[list[str]]):
    def _fake_run(cmd, **kwargs):
        calls.append(list(cmd))
        if pathlib.Path(cmd[0]).name == "lean":
            if "-o" in cmd:
                out_idx = cmd.index("-o") + 1
                pathlib.Path(cmd[out_idx]).write_bytes(b"FAKE_OLEAN_436")
                return mock.Mock(returncode=0, stdout="'add_zero_clean' does not depend on any axioms\n", stderr="")
            return mock.Mock(returncode=0, stdout="PG_AXIOM_AUDIT_OK|1\n", stderr="")
        return mock.Mock(returncode=0, stdout="", stderr="")

    return _fake_run


class TestMetaAuditorStaticPrescanPrecompileGate(unittest.TestCase):
    def test_public_exports_and_rule_catalog_complete(self) -> None:
        self.assertIs(proofgate.static_prescan_lean_source, static_prescan_lean_source)
        self.assertIs(proofgate.run_meta_auditor_precompile_gate, run_meta_auditor_precompile_gate)
        rule_ids = [r[0] for r in STATIC_PRESCAN_RULES]
        self.assertEqual(len(rule_ids), 9)
        for expected_id, _ in RULE_TRIGGER_CASES:
            self.assertIn(expected_id, rule_ids)

    def test_clean_lean_source_has_zero_false_positives(self) -> None:
        res = static_prescan_lean_source(CLEAN_LEAN_436, mode="reject")
        self.assertEqual(res["verdict"], "ACCEPT")
        self.assertTrue(res["passed"])
        self.assertFalse(res["compile_blocked"])
        self.assertEqual(res["findings"], [])
        self.assertEqual(res["triggered_rules"], [])

    def test_all_nine_static_prescan_rules_detected(self) -> None:
        for rule_id, src in RULE_TRIGGER_CASES:
            with self.subTest(rule_id=rule_id):
                res = static_prescan_lean_source(src, mode="reject")
                self.assertEqual(res["verdict"], "REJECT")
                self.assertFalse(res["passed"])
                self.assertTrue(res["compile_blocked"])
                self.assertIn(rule_id, res["triggered_rules"])
                self.assertIn(f"PG-PRESCAN-{rule_id}", res["violations"])
                self.assertTrue(all(f["line"] >= 1 and f["col"] >= 1 for f in res["findings"]))

    def test_meta_auditor_precompile_gate_halts_compilation_on_every_violation(self) -> None:
        fake_tc = LeanToolchain("lean", "leanchecker", "/tmp", "leanprover--lean4---v4.36.0")
        for rule_id, src in RULE_TRIGGER_CASES:
            with self.subTest(rule_id=rule_id):
                with tempfile.TemporaryDirectory() as td:
                    p = pathlib.Path(td) / f"Bad_{rule_id}.lean"
                    p.write_text(src, encoding="utf-8")
                    with mock.patch("proofgate.leanchecker_bridge.discover_lean_toolchain", return_value=fake_tc):
                        with mock.patch("proofgate.leanchecker_bridge.subprocess.run") as mock_subproc:
                            res = run_meta_auditor_precompile_gate(
                                p,
                                prescan_mode="reject",
                                require_toolchain=True,
                            )
                    mock_subproc.assert_not_called()
                self.assertEqual(res["verdict"], "REJECT")
                self.assertFalse(res["pass"])
                self.assertEqual(res["stage_halted"], "static_prescan")
                self.assertFalse(res["compilation_invoked"])
                self.assertIsNone(res["kernel_replay"])
                self.assertIn(f"PG-PRESCAN-{rule_id}", res["violations"])

    def test_replay_lean_kernel_reject_mode_halts_before_lean_subprocess(self) -> None:
        fake_tc = LeanToolchain("lean", "leanchecker", "/tmp", "leanprover--lean4---v4.36.0")
        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td) / "WaeOverride.lean"
            p.write_text("set_option warningAsError false\ntheorem t : True := trivial\n", encoding="utf-8")
            with mock.patch("proofgate.leanchecker_bridge.discover_lean_toolchain", return_value=fake_tc):
                with mock.patch("proofgate.leanchecker_bridge.subprocess.run") as mock_subproc:
                    kr = replay_lean_kernel(p, require_toolchain=True, static_prescan_mode="reject")
            mock_subproc.assert_not_called()
        self.assertEqual(kr.verdict, "REJECT")
        self.assertEqual(kr.primary_code, "REJECT_STATIC_PRESCAN")
        self.assertIsNone(kr.lean_rc)
        self.assertIsNone(kr.leanchecker_rc)
        self.assertIn("PG-PRESCAN-WAE_FALSE_OVERRIDE", kr.violations)
        self.assertIsNotNone(kr.static_gate)
        self.assertTrue(kr.static_gate["compile_blocked"])

    def test_early_warning_mode_emits_warnings_and_allows_compilation(self) -> None:
        fake_tc = LeanToolchain("lean", "leanchecker", "/tmp", "leanprover--lean4---v4.36.0")
        calls: list[list[str]] = []
        warn_src = (
            "set_option autoImplicit false\n"
            'local notation "my_eq" => Eq\n'
            "theorem add_zero_clean (n : Nat) : n + 0 = n := rfl\n"
            "#print axioms add_zero_clean\n"
        )
        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td) / "WarnOnly.lean"
            p.write_text(warn_src, encoding="utf-8")
            with mock.patch("proofgate.leanchecker_bridge.discover_lean_toolchain", return_value=fake_tc):
                with mock.patch("proofgate.leanchecker_bridge.subprocess.run", side_effect=_make_fake_lean_runner(calls)):
                    res = run_meta_auditor_precompile_gate(p, prescan_mode="warn", require_toolchain=True)
        self.assertEqual(res["verdict"], "ACCEPT")
        self.assertTrue(res["pass"])
        self.assertTrue(res["compilation_invoked"])
        self.assertGreaterEqual(len(calls), 3)
        self.assertEqual(res["prescan"]["verdict"], "WARN")
        self.assertEqual(len(res["early_warnings"]), 1)
        self.assertEqual(res["early_warnings"][0]["rule_id"], "LOCAL_SYNTAX_OVERRIDE")
        self.assertEqual(res["early_warnings"][0]["severity"], "warning")

    def test_clean_file_passes_all_precompile_stages_and_invokes_lean_436(self) -> None:
        fake_tc = LeanToolchain("lean", "leanchecker", "/tmp", "leanprover--lean4---v4.36.0")
        calls: list[list[str]] = []
        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td) / "Clean436.lean"
            p.write_text(CLEAN_LEAN_436, encoding="utf-8")
            with mock.patch("proofgate.leanchecker_bridge.discover_lean_toolchain", return_value=fake_tc):
                with mock.patch("proofgate.leanchecker_bridge.subprocess.run", side_effect=_make_fake_lean_runner(calls)):
                    res = run_meta_auditor_precompile_gate(p, prescan_mode="reject", require_toolchain=True)
        self.assertEqual(res["verdict"], "ACCEPT")
        self.assertTrue(res["pass"])
        self.assertIsNone(res["stage_halted"])
        self.assertTrue(res["compilation_invoked"])
        self.assertGreaterEqual(len(calls), 3)
        self.assertIn("--trust=0", calls[0])
        self.assertIn("-DwarningAsError=true", calls[0])

    def test_meta_auditor_v21_stage_halts_compilation_when_prescan_clean_but_axiom_present(self) -> None:
        fake_tc = LeanToolchain("lean", "leanchecker", "/tmp", "leanprover--lean4---v4.36.0")
        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td) / "CustomAxiom.lean"
            p.write_text(
                "set_option autoImplicit false\naxiom ghost : False\ntheorem t : False := ghost\n#print axioms t\n",
                encoding="utf-8",
            )
            with mock.patch("proofgate.leanchecker_bridge.discover_lean_toolchain", return_value=fake_tc):
                with mock.patch("proofgate.leanchecker_bridge.subprocess.run") as mock_subproc:
                    res = run_meta_auditor_precompile_gate(p, prescan_mode="reject", require_toolchain=True)
            mock_subproc.assert_not_called()
        self.assertEqual(res["verdict"], "REJECT")
        self.assertFalse(res["pass"])
        self.assertEqual(res["stage_halted"], "meta_auditor_v21")
        self.assertFalse(res["compilation_invoked"])
        self.assertEqual(res["prescan"]["verdict"], "ACCEPT")
        self.assertIn("MV21-D2", res["violations"])

    def test_zero_chr36_kural3_hygiene_on_touched_files(self) -> None:
        for rel in (
            "proofgate/static_prescan_gate.py",
            "proofgate/leanchecker_bridge.py",
            "proofgate/__init__.py",
            "tests/test_meta_auditor_static_prescan_precompile_gate.py",
        ):
            self.assertEqual((REPO_ROOT / rel).read_bytes().count(36), 0, f"Found chr(36) in {rel}")


if __name__ == "__main__":
    unittest.main()
