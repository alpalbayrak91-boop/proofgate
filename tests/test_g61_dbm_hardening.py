#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Regression tests for ProofGate G6.1 attribute-shadowing, De Bruijn scope,
exact Nat/Int DBM vacuity, non-clamping Cauchy-Schwarz PSD, and CLI/lean_gate wiring.
"""

from __future__ import annotations

import ast
import os
import pathlib
import random
import shutil
import subprocess
import tempfile
import unittest
from typing import List, Tuple

from proofgate import action_runner, cli, g61_dbm_hardening as g61, lean_gate


_ELAN_LEAN = pathlib.Path.home() / ".elan" / "bin" / "lean"
LEAN_BIN = shutil.which("lean") or (str(_ELAN_LEAN) if _ELAN_LEAN.exists() else None)
REQUIRE_LEAN = os.environ.get("PROOFGATE_REQUIRE_LEAN_TESTS", "0") == "1"


class TestG61DbmHardeningUnit(unittest.TestCase):
    def test_01_ast_purity_and_hygiene(self) -> None:
        mod_path = pathlib.Path(g61.__file__).resolve()
        tst_path = pathlib.Path(__file__).resolve()
        for p in (mod_path, tst_path):
            txt = p.read_text(encoding="utf-8")
            self.assertEqual(txt.count(chr(36)), 0, f"{p.name} contains chr(36)")
            tree = ast.parse(txt)
            n_assert = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
            self.assertEqual(n_assert, 0, f"{p.name} contains ast.Assert")
        purity = g61.audit_gate_ast_purity_g61()
        for k, v in purity.items():
            self.assertEqual(v, 0, f"Gate AST purity violated: {k}={v}")

    def test_02_32_case_ablation_attacks_and_cleans(self) -> None:
        auditor = g61.ProofGateG61Auditor()
        attacks: List[Tuple[str, str]] = [
            ("A01_attr_simp_log", "@[simp] theorem a01 (x : Real) : Real.log x = 0 := by sorry"),
            ("A02_attr_multi_div", "@[inline, reducible] def a02 (x : Real) : Real := 1 / x"),
            ("A03_abbrev_body_inv", "abbrev a03 (x : Real) : Real := x⁻¹"),
            (
                "A04_sec_prem_shadow",
                "section S\nvariable (x : Real) (hx : 0 < x)\ntheorem a04 (x : Real) : Real.log x = 0 := by sorry\nend S",
            ),
            (
                "A05_forall_shadow",
                "theorem a05 (x : Real) (hx : 0 < x) : forall (x : Real), Real.log x = 0 := by sorry",
            ),
            (
                "A06_let_type_shadow",
                "theorem a06 (x : Real) (hx : 0 < x) : let x : Real := 0; Real.log x = 0 := by sorry",
            ),
            ("A07_compound_natsub_r", "theorem a07 (n m : Nat) : n - (m + 1) = 0 := by sorry"),
            ("A08_compound_natsub_l", "theorem a08 (n k : Nat) : (n + 1) - k = 0 := by sorry"),
            ("A09_zero_minus_nat", "theorem a09 (n : Nat) : 0 - n = 0 := by sorry"),
            ("A10_tsum_lambda", "theorem a10 (f : Nat -> Real) : tsum (fun n => f n) = 0 := by sorry"),
            ("A11_poly_paren_dot", "theorem a11 (p q : Polynomial Real) : (p * q).natDegree = 0 := by sorry"),
            ("A12_zpow_neg3", "theorem a12 (x : Real) : x ^ (-3 : Int) = 0 := by sorry"),
            ("A13_zpow_paren", "theorem a13 (x y : Real) : (x - y) ^ (-1 : Int) = 0 := by sorry"),
            ("A14_nat_vac_gap", "theorem a14 (n : Nat) (h1 : 0 < n) (h2 : n < 1) : False := by sorry"),
            ("A15_int_vac_gap", "theorem a15 (k n : Int) (h1 : k < n) (h2 : n < k + 1) : False := by sorry"),
            ("A16_eq_diseq_vac", "theorem a16 (x y : Real) (h1 : x <= y) (h2 : y <= x) (h3 : x != y) : False := by sorry"),
        ]
        cleans: List[Tuple[str, str]] = [
            ("C01_attr_guarded_log", "@[simp] theorem c01 (x : Real) (hx : 0 < x) : Real.log x = Real.log x := by rfl"),
            ("C02_abbrev_guarded_div", "abbrev c02 (x : Real) (hx : x != 0) : Real := 1 / x"),
            (
                "C03_sec_inherited_ok",
                "section S\nvariable (x : Real) (hx : 0 < x)\ntheorem c03 (y : Real) : Real.log x = Real.log x := by rfl\nend S",
            ),
            ("C04_monotone_shift_log", "theorem c04 (x : Real) (hx : 0 <= x) : Real.log (x + 1) >= 0 := by sorry"),
            ("C05_nat_shift_log", "theorem c05 (n : Nat) : Real.log (n + 1) >= 0 := by sorry"),
            ("C06_pow_nonzero_div", "theorem c06 (x : Real) (hx : x != 0) : 1 / (x ^ 2) > 0 := by sorry"),
            ("C07_prod_nonzero_poly", "theorem c07 (p q : Polynomial Real) (hp : p != 0) (hq : q != 0) : (p * q).natDegree >= 0 := by sorry"),
            ("C08_guarded_natsub", "theorem c08 (n m : Nat) (h : m <= n) : n - m + m = n := by omega"),
            ("C09_guarded_natsub_zero", "theorem c09 (n : Nat) : n - 0 = n := by rfl"),
            ("C10_guarded_tsum", "theorem c10 (f : Nat -> Real) (hf : Summable f) : tsum (fun n => f n) = tsum f := by rfl"),
            ("C11_guarded_zpow_neg2", "theorem c11 (x : Real) (hx : x != 0) : x ^ (-2 : Int) > 0 := by sorry"),
            ("C12_guarded_zpow_diff", "theorem c12 (x y : Real) (h : x != y) : (x - y) ^ (-1 : Int) != 0 := by sorry"),
            ("C13_nat_sat_lt1", "theorem c13 (n : Nat) (h : n < 1) : n = 0 := by omega"),
            ("C14_int_sat_gap2", "theorem c14 (k n : Int) (h1 : k < n) (h2 : n < k + 2) : n = k + 1 := by omega"),
            ("C15_diseq_sat", "theorem c15 (x y : Real) (h1 : x <= y) (h2 : x != y) : x < y := by sorry"),
            ("C16_exp_log_ok", "theorem c16 (x : Real) : Real.log (Real.exp x) = x := by simp"),
        ]
        for name, src in attacks:
            with self.subTest(attack=name):
                rep = auditor.audit_source(src)
                self.assertEqual(rep.verdict, "REJECT", f"{name} must be REJECT")
        for name, src in cleans:
            with self.subTest(clean=name):
                rep = auditor.audit_source(src)
                self.assertEqual(rep.verdict, "ACCEPT", f"{name} must be ACCEPT, got {rep.findings}")

    def test_03_psd_cauchy_schwarz_non_clamping_and_vendi(self) -> None:
        r_cs1 = g61.compute_psd_vas_vendi_g61([[1.0, 5.0], [5.0, 1.0]])
        self.assertFalse(r_cs1["psd_valid"])
        self.assertIn("cauchy_schwarz_violation", str(r_cs1["reason"]))

        r_cs2 = g61.compute_psd_vas_vendi_g61([[1.0, -2.5], [-2.5, 1.0]])
        self.assertFalse(r_cs2["psd_valid"])
        self.assertIn("cauchy_schwarz_violation", str(r_cs2["reason"]))

        r_zn = g61.compute_psd_vas_vendi_g61([[0.0, 0.5], [0.5, 1.0]])
        self.assertFalse(r_zn["psd_valid"])
        self.assertIn("zero_norm", str(r_zn["reason"]))

        r_nd = g61.compute_psd_vas_vendi_g61([[-0.1, 0.0], [0.0, 1.0]])
        self.assertFalse(r_nd["psd_valid"])
        self.assertIn("negative_diagonal", str(r_nd["reason"]))

        proofs = [
            {"deps": ["Real.log_pos", "linarith"], "tactics": ["intro", "linarith"], "syntax": ["Real.log", "<"]},
            {"deps": ["Real.log_pos", "linarith"], "tactics": ["intro", "linarith"], "syntax": ["Real.log", "<"]},
            {"deps": ["Nat.sub_add_cancel", "omega"], "tactics": ["induction", "omega"], "syntax": ["Nat", "-"]},
            {"deps": ["Polynomial.natDegree_mul"], "tactics": ["rw", "simp"], "syntax": ["Polynomial", "natDegree"]},
            {"deps": ["Summable.tsum_add", "Filter.Tendsto"], "tactics": ["apply", "exact"], "syntax": ["tsum", "Summable"]},
        ]
        k_mat = g61.compute_multilevel_proof_kernel_g61(proofs)
        vendi = g61.compute_psd_vas_vendi_g61(k_mat)
        self.assertTrue(vendi["psd_valid"])
        self.assertGreater(float(vendi["vs_2"]), 3.0)

        sel = g61.select_iterative_schur_lev_g61(k_mat, k_select=4)
        chosen = set(sel["selected_indices"])
        self.assertTrue({2, 3, 4}.issubset(chosen))
        self.assertEqual(len(chosen), 4)
        self.assertTrue(sel["subset_gap"]["psd_valid"])
        self.assertGreater(float(sel["subset_gap"]["gap_score"]), 0.4)

    def test_04_supermodular_gate_5000_pbt(self) -> None:
        rng = random.Random(20261215)
        min_pass = g61.proofgate_g61_zerodunder_supermodular_gate_bps(1, 30, 50, 96, 1)
        max_pass = g61.proofgate_g61_zerodunder_supermodular_gate_bps(1, 100, 100, 100, 1)
        pol_fail = g61.proofgate_g61_zerodunder_supermodular_gate_bps(1, 29, 50, 96, 1)
        ood_fail = g61.proofgate_g61_zerodunder_supermodular_gate_bps(1, 101, 50, 96, 1)
        self.assertEqual(min_pass, 4200)
        self.assertEqual(max_pass, 15760)
        self.assertEqual(pol_fail, -26000)
        self.assertEqual(ood_fail, -29000)
        self.assertEqual(min_pass - pol_fail, 30200)

        class _HostileInt(int):
            def __eq__(self, other: object) -> bool:
                raise RuntimeError("HOSTILE_EQ_INVOKED")

            def __lt__(self, other: object) -> bool:
                raise RuntimeError("HOSTILE_LT_INVOKED")

        self.assertEqual(g61.proofgate_g61_zerodunder_supermodular_gate_bps(_HostileInt(1), 50, 60, 98, 1), -30000)
        self.assertEqual(g61.proofgate_g61_zerodunder_supermodular_gate_bps(True, 50, 60, 98, 1), -30000)

        for _ in range(5000):
            b = rng.randint(30, 99)
            c = rng.randint(50, 99)
            d = rng.randint(96, 99)
            f000 = g61.proofgate_g61_zerodunder_supermodular_gate_bps(1, b, c, d, 1)
            f100 = g61.proofgate_g61_zerodunder_supermodular_gate_bps(1, b + 1, c, d, 1)
            f010 = g61.proofgate_g61_zerodunder_supermodular_gate_bps(1, b, c + 1, d, 1)
            f001 = g61.proofgate_g61_zerodunder_supermodular_gate_bps(1, b, c, d + 1, 1)
            f110 = g61.proofgate_g61_zerodunder_supermodular_gate_bps(1, b + 1, c + 1, d, 1)
            f101 = g61.proofgate_g61_zerodunder_supermodular_gate_bps(1, b + 1, c, d + 1, 1)
            f011 = g61.proofgate_g61_zerodunder_supermodular_gate_bps(1, b, c + 1, d + 1, 1)
            self.assertGreater(f100, f000)
            self.assertGreater(f010, f000)
            self.assertGreater(f001, f000)
            self.assertEqual((f110 - f100 - f010 + f000, f101 - f100 - f001 + f000, f011 - f010 - f001 + f000), (2, 2, 2))

    def test_05_sarif_v210_export(self) -> None:
        rep = g61.ProofGateG61Auditor().audit_source(
            "@[simp] theorem s1 (x : Real) : Real.log x = 0 := by sorry"
        )
        sarif = g61.export_sarif_v210_g61(rep, artifact_uri="demo.lean")
        self.assertEqual(sarif["version"], "2.1.0")
        self.assertEqual(len(sarif["runs"]), 1)
        results = sarif["runs"][0]["results"]
        self.assertEqual(len(results), 1)
        self.assertEqual(results[0]["ruleId"], "RealLogStrictPosGuardV6")

    def test_06_lean_gate_cli_and_action_runner_integration(self) -> None:
        self.assertIn("check-g61-dbm", action_runner.ALLOWED_ACTION_MODES)
        self.assertIn("g61-dbm", action_runner.ALLOWED_ACTION_MODES)

        bad_src = "@[simp] theorem bad_attr (n m : Nat) : n - (m + 1) = n - (m + 1) := rfl\n#print axioms bad_attr\n"
        good_src = "theorem good_add (n : Nat) : n + 0 = n := Nat.add_zero n\n#print axioms good_add\n"

        res_bad = lean_gate.check_lean_source(bad_src, check_g61_dbm=True)
        self.assertEqual(res_bad.verdict, "REJECT")
        self.assertTrue(any(v.startswith("REJECT_G61_") for v in res_bad.violations))

        res_good = lean_gate.check_lean_source(good_src, check_g61_dbm=True)
        self.assertEqual(res_good.verdict, "ACCEPT")

        with tempfile.TemporaryDirectory(prefix="pg_g61_cli_") as td:
            p_bad = pathlib.Path(td) / "Bad.lean"
            p_good = pathlib.Path(td) / "Good.lean"
            p_bad.write_text(bad_src, encoding="utf-8")
            p_good.write_text(good_src, encoding="utf-8")
            self.assertEqual(cli.main(["check-g61-dbm", str(p_bad)]), 1)
            self.assertEqual(cli.main(["check-g61-dbm", str(p_good)]), 0)
            self.assertEqual(cli.main(["check-lean", "--g61-dbm", str(p_bad)]), 1)
            self.assertEqual(cli.main(["check-lean", "--g61-dbm", str(p_good)]), 0)


    def test_08_nested_attr_multibinder_shadow_and_chained_dbm_rejected(self) -> None:
        bypasses = {
            "G61_same_line_nested_attr": (
                "@[simp [foo]] theorem bad_same_line_attr (x : Int) (h1 : x < 0) (h2 : 0 < x) : x = 1 := by omega\n"
            ),
            "G61_multibinder_fun_shadow": (
                "section\n"
                "variable (y : Nat) (hy : y > 0)\n"
                "theorem bad_shadow_y : (fun (x : Nat) (y : Nat) => 1 / y) = (fun x y => 1 / y) := rfl\n"
                "end\n"
            ),
            "G61_chained_dbm_ineq": (
                "theorem bad_chained_dbm (x : Int) (h : 0 < x < 1) : x = 2 := by omega\n"
            ),
        }
        for label, src in bypasses.items():
            with self.subTest(bypass=label):
                res = g61.audit_g61_dbm_source(src)
                self.assertEqual(res["verdict"], "REJECT", f"{label} bypassed G6.1 with ACCEPT")
                self.assertGreaterEqual(len(res["findings"]), 1)

        clean_controls = {
            "G61_clean_nested_attr_guarded": (
                "@[simp [foo]] theorem ok_nested_attr (x : Int) (h : 0 < x) : x = x := rfl\n"
            ),
            "G61_clean_multibinder_unshadowed": (
                "section\n"
                "variable (y : Nat) (hy : y > 0)\n"
                "theorem ok_unshadowed_y : (fun (x : Nat) => x + 1 / y) = (fun x => x + 1 / y) := rfl\n"
                "end\n"
            ),
            "G61_clean_satisfiable_chained_dbm": (
                "theorem ok_chained_dbm (x : Int) (h : 0 < x < 2) : x = 1 := by omega\n"
            ),
        }
        for label, src in clean_controls.items():
            with self.subTest(control=label):
                res = g61.audit_g61_dbm_source(src)
                self.assertEqual(res["verdict"], "ACCEPT", f"{label} caused false rejection: {res['findings']}")
                self.assertEqual(len(res["findings"]), 0)


    def test_09_deep_nested_attr_multiline_tuple_match_shadow_rejected(self) -> None:
        bypasses = {
            "G61_deep_nested_attr": (
                "@[simp [foo [bar]]] theorem bad_deep_attr (x : Int) (h1 : x < 0) (h2 : 0 < x) : x = 1 := by omega\n"
            ),
            "G61_multiline_fun_shadow": (
                "section\n"
                "variable (y : Nat) (hy : y > 0)\n"
                "theorem bad_ml_fun : (fun (x : Nat)\n"
                "    (y : Nat) => 1 / y) 1 0 = 0 := rfl\n"
                "end\n"
            ),
            "G61_tuple_fun_shadow": (
                "section\n"
                "variable (y : Nat) (hy : y > 0)\n"
                "theorem bad_tuple_fun : (fun (x, y) => 1 / y) (1, 0) = 0 := rfl\n"
                "end\n"
            ),
            "G61_match_arm_shadow": (
                "section\n"
                "variable (y : Nat) (hy : y > 0)\n"
                "theorem bad_match : (match (0 : Nat) with | y => 1 / y) = 0 := rfl\n"
                "end\n"
            ),
            "G61_match_ctor_shadow": (
                "section\n"
                "variable (y : Nat) (hy : y > 0)\n"
                "theorem bad_match_ctor : (match (1 : Nat) with | 0 => 0 | Nat.succ y => 1 / y) = 0 := rfl\n"
                "end\n"
            ),
        }
        for label, body in bypasses.items():
            with self.subTest(bypass=label):
                res = g61.audit_g61_dbm_source(body)
                self.assertEqual(res["verdict"], "REJECT", f"{label} bypassed G6.1 with ACCEPT")
                self.assertGreaterEqual(len(res["findings"]), 1)

        clean_controls = {
            "G61_clean_deep_nested_attr": (
                "@[simp [foo [bar]]] theorem ok_deep_attr (x : Int) (h : 0 < x) : x = x := rfl\n"
            ),
            "G61_clean_multiline_fun_unshadowed": (
                "section\n"
                "variable (y : Nat) (hy : y > 0)\n"
                "theorem ok_ml_fun : (fun (x : Nat)\n"
                "    (z : Nat) => x + z + 1 / y) 1 2 = 3 + 1 / y := rfl\n"
                "end\n"
            ),
            "G61_clean_tuple_fun_unshadowed": (
                "section\n"
                "variable (y : Nat) (hy : y > 0)\n"
                "theorem ok_tuple_fun : (fun (x, z) => x + z + 1 / y) (1, 2) = 3 + 1 / y := rfl\n"
                "end\n"
            ),
            "G61_clean_match_unshadowed": (
                "section\n"
                "variable (y : Nat) (hy : y > 0)\n"
                "theorem ok_match : (match (1 : Nat) with | 0 => 1 / y | Nat.succ z => z + 1 / y) = 1 / y := by simp\n"
                "end\n"
            ),
        }
        for label, body in clean_controls.items():
            with self.subTest(control=label):
                res = g61.audit_g61_dbm_source(body)
                self.assertEqual(res["verdict"], "ACCEPT", f"{label} caused false rejection: {res['findings']}")
                self.assertEqual(len(res["findings"]), 0)


class TestG61DbmHardeningLiveLean(unittest.TestCase):
    def test_07_live_lean436_compile_and_g61_reject_vs_accept(self) -> None:
        if not LEAN_BIN:
            if REQUIRE_LEAN:
                self.fail("lean binary required when PROOFGATE_REQUIRE_LEAN_TESTS=1")
            self.skipTest("lean binary not available in PATH")

        live_attacks = [
            ("G61-D1a_attr_simp_natsub", "@[simp] theorem bad_attr (n m : Nat) : n - (m + 1) = n - (m + 1) := rfl\n#print axioms bad_attr\n"),
            ("G61-D1b_abbrev_div", "abbrev bad_abv (x : Int) : Int := 1 / x\n"),
            ("G61-D1c_sec_prem_shadow", "section S\nvariable (n : Nat) (hn : 1 <= n)\ntheorem bad_shadow (n : Nat) : n - 1 = n - 1 := rfl\nend S\n#print axioms bad_shadow\n"),
            ("G61-D2a_compound_natsub", "theorem bad_nsub (n m : Nat) : n - (m + 1) = n - (m + 1) := rfl\n#print axioms bad_nsub\n"),
            ("G61-D2b_zero_minus_nat", "theorem bad_zsub (n : Nat) : 0 - n = 0 := Nat.zero_sub n\n#print axioms bad_zsub\n"),
        ]
        live_clean = ("G61-C0_clean_guarded", "theorem good_add (n : Nat) : n + 0 = n := Nat.add_zero n\n#print axioms good_add\n")

        with tempfile.TemporaryDirectory(prefix="pg_g61_live_") as td:
            for name, src in live_attacks:
                fp = pathlib.Path(td) / f"{name.replace('-', '_')}.lean"
                fp.write_text(src, encoding="utf-8")
                r = subprocess.run([LEAN_BIN, "--trust=0", str(fp)], capture_output=True, text=True, check=False)
                self.assertEqual(r.returncode, 0, f"Lean failed to compile {name}: {r.stderr}")
                res = lean_gate.check_lean_source(src, check_g61_dbm=True)
                self.assertEqual(res.verdict, "REJECT", f"G6.1 must reject {name}")

            fp_c = pathlib.Path(td) / "G61_C0.lean"
            fp_c.write_text(live_clean[1], encoding="utf-8")
            r_c = subprocess.run([LEAN_BIN, "--trust=0", str(fp_c)], capture_output=True, text=True, check=False)
            self.assertEqual(r_c.returncode, 0, f"Lean failed to compile clean: {r_c.stderr}")
            res_c = lean_gate.check_lean_source(live_clean[1], check_g61_dbm=True)
            self.assertEqual(res_c.verdict, "ACCEPT", f"G6.1 must accept clean: {res_c.violations}")


if __name__ == "__main__":
    unittest.main()
