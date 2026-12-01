#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: Apache-2.0
"""Regression and adversarial tests for OC-EMI-V591-D0 G30 import repair and G30-D0-HARD-01..06."""
from __future__ import annotations

import importlib.util
import pathlib
import random
import unittest

import proofgate
import proofgate.lean_gate as lg
from proofgate.lean_gate import (
    G30_TAINT_CLEAN,
    G30_TAINT_CONDITIONAL,
    G30_TAINT_JUNK_VALUE,
    G30_TAINT_KERNEL_ESCAPE,
    G30_TAINT_NAMES,
    G30_TAINT_VACUOUS,
    G30InspectableWitness,
    InspectableWitness,
    TAINT_CLEAN,
    TAINT_CONDITIONAL,
    TAINT_JUNK_VALUE,
    TAINT_KERNEL_ESCAPE,
    TAINT_NAMES,
    TAINT_VACUOUS,
    audit_compguard_module_graph,
    audit_lean_declaration_g30,
    audit_lean_source,
    check_lean_source,
    g30_lattice_join,
    lattice_join,
    verify_g30_export_contract,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
LEAN_GATE_PATH = REPO_ROOT / "proofgate" / "lean_gate.py"


class TestLeanGateG30ImportAndHardening(unittest.TestCase):
    def test_d0_hard01_standalone_spec_load_and_export_contract(self) -> None:
        spec = importlib.util.spec_from_file_location("standalone_lean_gate_probe", LEAN_GATE_PATH)
        self.assertIsNotNone(spec)
        assert spec is not None and spec.loader is not None
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)

        self.assertTrue(hasattr(mod, "__all__"), "lean_gate.py must declare explicit __all__")
        contract = verify_g30_export_contract()
        self.assertTrue(contract["ok"], contract)
        self.assertEqual(G30_TAINT_CLEAN, TAINT_CLEAN)
        self.assertEqual(G30_TAINT_CONDITIONAL, TAINT_CONDITIONAL)
        self.assertEqual(G30_TAINT_JUNK_VALUE, TAINT_JUNK_VALUE)
        self.assertEqual(G30_TAINT_VACUOUS, TAINT_VACUOUS)
        self.assertEqual(G30_TAINT_KERNEL_ESCAPE, TAINT_KERNEL_ESCAPE)
        self.assertIs(G30_TAINT_NAMES, TAINT_NAMES)
        self.assertIs(G30InspectableWitness, InspectableWitness)
        self.assertIs(g30_lattice_join, lattice_join)
        self.assertIs(audit_lean_source, check_lean_source)

        # Standalone module must still catch Lean 4.36 decide +native fail-closed
        res_nat = mod.check_lean_source(
            "set_option autoImplicit false\ntheorem t : 1 = 1 := by decide +native\n#print axioms t\n",
            strict=True,
        )
        self.assertEqual(res_nat.verdict, "REJECT")
        self.assertIn("REJECT_NATIVE_DECIDE_PLUS_NATIVE", res_nat.violations)

        # Package top-level __init__.py parity
        for sym in (
            "G30_TAINT_CLEAN",
            "G30_TAINT_CONDITIONAL",
            "G30_TAINT_JUNK_VALUE",
            "G30_TAINT_VACUOUS",
            "G30_TAINT_KERNEL_ESCAPE",
            "G30_TAINT_NAMES",
            "G30InspectableWitness",
            "g30_lattice_join",
            "audit_lean_declaration_g30",
            "audit_compguard_module_graph",
        ):
            self.assertTrue(hasattr(proofgate, sym), f"Missing top-level export: {sym}")

    def test_d0_hard02_no_false_divzero_from_slash_in_comment(self) -> None:
        src = (
            "set_option autoImplicit false\n"
            "/- harmless comment containing slash -/\n"
            "theorem bad_poly (p : Polynomial Real) : p.natDegree = 0 := by rfl\n"
            "#print axioms bad_poly\n"
        )
        res = check_lean_source(src, strict=True, check_g30_polarity_junk=True)
        self.assertEqual(res.verdict, "REJECT")
        self.assertIn("REJECT_G30_JUNK_VALUE", res.violations)
        self.assertIn("REJECT_PG_G30_JUNK_POLYZERO_DOT", res.violations)
        self.assertNotIn("REJECT_PG_G30_JUNK_DIVZERO", res.violations)

    def test_d0_hard03_subtype_double_slash_not_misclassified_as_div(self) -> None:
        src = (
            "set_option autoImplicit false\n"
            "theorem clean_sub (x : { n : Nat // n > 0 }) : x.val >= 1 := by omega\n"
            "#print axioms clean_sub\n"
        )
        ws = audit_lean_declaration_g30("clean_sub", src)
        self.assertEqual(ws, [], f"Subtype // false positive: {ws}")
        res = check_lean_source(src, strict=True, check_g30_polarity_junk=True)
        self.assertEqual(res.verdict, "ACCEPT", res.violations)

    def test_d0_hard04_mixed_discrete_continuous_dbm_no_false_vacuity(self) -> None:
        src = (
            "set_option autoImplicit false\n"
            "theorem clean_mixed (a : Nat) (b : Real) (h1 : a < b) (h2 : b < a + 1) : 0 < b := by linarith\n"
            "#print axioms clean_mixed\n"
        )
        ws = audit_lean_declaration_g30("clean_mixed", src)
        self.assertEqual(ws, [], f"Mixed Nat/Real false vacuity: {ws}")
        res = check_lean_source(src, strict=True, check_g30_polarity_junk=True)
        self.assertEqual(res.verdict, "ACCEPT", res.violations)

        # Pure discrete (a b : Nat) with a < b and b < a + 1 IS vacuous
        bad_disc = "theorem bad_disc (a b : Nat) (h1 : a < b) (h2 : b < a + 1) : False := by omega"
        ws_bad = audit_lean_declaration_g30("bad_disc", bad_disc)
        self.assertIn("PG-G30-DBM-VACUOUS", [w.rule_id for w in ws_bad])

    def test_d0_hard05_decl_slice_boundary_no_trailing_def_bleed(self) -> None:
        src = (
            "set_option autoImplicit false\n"
            "theorem clean_first (n : Nat) : n + 0 = n := by omega\n"
            "def helper_div (x : Real) : Real := 1 / x\n"
            "#print axioms clean_first\n"
        )
        res = check_lean_source(src, strict=True, check_g30_junk_guards=True)
        self.assertEqual(res.verdict, "ACCEPT", res.violations)

    def test_d0_hard06_compguard_lease_code_only_and_unicode_tsum(self) -> None:
        decls = {
            "comment_only_tsum": "-- mentions tsum in comment\ntheorem comment_only_tsum (n : Nat) : n = n := rfl",
            "unicode_tsum_unleased": "theorem unicode_tsum_unleased (f : Nat -> Real) (hf : Summable f) : \u2211' (n : \u2115), f n = 0 := rfl",
        }
        deps = {"comment_only_tsum": [], "unicode_tsum_unleased": []}
        leases = {"comment_only_tsum": set(), "unicode_tsum_unleased": set()}
        res = audit_compguard_module_graph(decls, deps, capability_leases=leases)
        self.assertEqual(res["effective_taint"]["comment_only_tsum"], TAINT_CLEAN)
        self.assertEqual(res["effective_taint"]["unicode_tsum_unleased"], TAINT_JUNK_VALUE)
        self.assertFalse(res["raw_leak_detected"])

    def test_pbt_10000_lattice_join_algebra_and_zero_chr36(self) -> None:
        rng = random.Random(20261128)
        pool = [-5, -1, 0, 1, 2, 3, 4, 5, 99, True, False, "2", None]
        for _ in range(10_000):
            a = rng.choice(pool)
            b = rng.choice(pool)
            c = rng.choice(pool)
            self.assertEqual(g30_lattice_join(a, b), lattice_join(a, b))
            self.assertEqual(lattice_join(a, b), lattice_join(b, a))
            self.assertEqual(lattice_join(lattice_join(a, b), c), lattice_join(a, lattice_join(b, c)))
            if type(a) is int and 0 <= a <= 4:
                self.assertEqual(lattice_join(a, a), a)
            else:
                self.assertEqual(lattice_join(a, b), TAINT_KERNEL_ESCAPE)
        for p in (LEAN_GATE_PATH, pathlib.Path(__file__).resolve()):
            self.assertNotIn(36, p.read_bytes(), f"KURAL-3 chr(36) in {p}")



    def test_d0_hard07_cli_check_lean_g30_polarity_junk_flag(self) -> None:
        import subprocess
        import sys
        import tempfile

        bad_poly_src = chr(10).join([
            "set_option autoImplicit false",
            "theorem bad_poly (p : Polynomial Real) : p.natDegree = 0 := by rfl",
            "#print axioms bad_poly",
            "",
        ])
        clean_src = chr(10).join([
            "set_option autoImplicit false",
            "theorem clean_thm (n : Nat) : n + 0 = n := by omega",
            "#print axioms clean_thm",
            "",
        ])
        with tempfile.TemporaryDirectory() as td:
            p_bad = pathlib.Path(td) / "bad_poly.lean"
            p_bad.write_text(bad_poly_src, encoding="utf-8")
            proc_bad = subprocess.run(
                [sys.executable, "-m", "proofgate.cli", "check-lean", str(p_bad), "--strict", "--g30-polarity-junk"],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
                timeout=15,
            )
            self.assertEqual(proc_bad.returncode, 1, proc_bad.stdout + proc_bad.stderr)
            self.assertIn("REJECT_G30_JUNK_VALUE", proc_bad.stdout)

            p_clean = pathlib.Path(td) / "clean_thm.lean"
            p_clean.write_text(clean_src, encoding="utf-8")
            proc_clean = subprocess.run(
                [sys.executable, "-m", "proofgate.cli", "check-lean", str(p_clean), "--strict", "--g30-polarity-junk"],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
                timeout=15,
            )
            self.assertEqual(proc_clean.returncode, 0, proc_clean.stdout + proc_clean.stderr)
            self.assertIn("ACCEPT", proc_clean.stdout)


if __name__ == "__main__":
    unittest.main()
