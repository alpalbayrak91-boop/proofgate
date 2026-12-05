# SPDX-License-Identifier: MIT
"""42-case adversarial & soundness regression suite for ProofGate G30 curried `: False` MUS gate."""
from __future__ import annotations

import io
import json
import pathlib
import shutil
import subprocess
import unittest
from contextlib import redirect_stdout

from proofgate.cli import main as cli_main
from proofgate.lean_gate import (
    TAINT_VACUOUS,
    audit_lean_declaration_g30,
    check_lean_source,
    classify_unsat_refutation_g30,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
SOUNDNESS_FILE = REPO_ROOT / "formal" / "ProofGateG30FalseRefutationSoundness.lean"
TRILOGY6_FILE = REPO_ROOT / "formal" / "ProofGateCoreV21Trilogy6Soundness.lean"


def _wrap_module(decl: str, fqn: str = "t") -> str:
    return f"set_option autoImplicit false\n{decl}\n#print axioms {fqn}\n"


class TestG30CurriedRefutationMusGate(unittest.TestCase):
    def test_genuine_minimal_curried_false_refutations(self) -> None:
        genuine_sigs = [
            "theorem g1 (x : Nat) (h1 : x < 1) (h2 : x != 0) : False",
            "theorem g2 (x : Nat) (h1 : x < 1) (h2 : (x != 0) = true) : False",
            "theorem g3 (x lo hi : Int) (hlo : lo <= x) (hhi : x <= hi) (heq : lo = hi) (hne : x != lo) : False",
            "theorem g4 (x k : Nat) (hlo : k <= x) (hhi : x < k + 1) (hne : x != k) : False",
            "theorem g5 (x k : Int) (hlo : k <= x) (hhi : x <= k + 1) (hne0 : x != k) (hne1 : x != k + 1) : False",
            "theorem g6 (x : Nat) : x < 1 -> x != 0 -> False",
        ]
        for idx, sig in enumerate(genuine_sigs, start=1):
            self.assertEqual(classify_unsat_refutation_g30(sig), "GENUINE_REFUTATION", sig)
            decl = f"{sig} := by omega"
            fqn = f"g{idx}"
            mod = _wrap_module(decl, fqn)
            res_default = check_lean_source(mod, strict=True, check_g30_polarity_junk=True)
            self.assertEqual(res_default.verdict, "REJECT", sig)
            self.assertIn("REJECT_VACUOUS_HYPOTHESIS", res_default.violations)
            res_optin = check_lean_source(
                mod,
                strict=True,
                allow_curried_refutation=True,
                check_g30_polarity_junk=True,
            )
            self.assertEqual(res_optin.verdict, "ACCEPT", f"{sig}: {res_optin.violations}")
            self.assertEqual(res_optin.vacuous_theorems, [])
            g30_default = audit_lean_declaration_g30(fqn, decl, allow_curried_refutation=False)
            self.assertTrue(any(w.taint_level == TAINT_VACUOUS for w in g30_default), sig)
            g30_optin = audit_lean_declaration_g30(fqn, decl, allow_curried_refutation=True)
            self.assertFalse(any(w.taint_level == TAINT_VACUOUS for w in g30_optin), sig)

    def test_v1_and_v5_nonfalse_and_compound_false_goals_rejected(self) -> None:
        bad_goals = [
            "theorem v1a (x : Nat) (h1 : x < 1) (h2 : x != 0) : x = 999",
            "theorem v1b (a b : Int) (h1 : a < b) (h2 : b < a) : a = 0",
            "theorem v5a (x : Nat) (h1 : x < 1) (h2 : x != 0) : False ∧ x = 999",
            "theorem v5b (x : Nat) (h1 : x < 1) (h2 : x != 0) : x = 999 ∧ False",
            "theorem v5c (x : Nat) (h1 : x < 1) (h2 : x != 0) : False ↔ True",
            "theorem v5d (x : Nat) (h1 : x < 1) (h2 : x != 0) : 0 = 1",
        ]
        for sig in bad_goals:
            nm = sig.split()[1]
            self.assertEqual(classify_unsat_refutation_g30(sig), "EX_FALSO_VACUITY", sig)
            mod = _wrap_module(f"{sig} := by omega", nm)
            for flag in (False, True):
                res = check_lean_source(mod, strict=True, allow_curried_refutation=flag, check_g30_polarity_junk=True)
                self.assertEqual(res.verdict, "REJECT", f"{sig} flag={flag}")
                self.assertIn("REJECT_VACUOUS_HYPOTHESIS", res.violations)

    def test_v2_and_v4_degenerate_single_or_bundled_false_rejected(self) -> None:
        degenerate_sigs = [
            "theorem v2a (h : False) : False",
            "theorem v2b (x : Nat) (h : x < 0) : False",
            "theorem v2c (h : 0 = 1) : False",
            "theorem v2d (x : Nat) (h1 h2 : x < 0) : False",
            "theorem v4a (x : Nat) (h : x < 1 ∧ x != 0) : False",
            "theorem v4b (x y : Nat) (h : x < 1 ∧ x != 0) (hy : y < 5) : False",
        ]
        for sig in degenerate_sigs:
            nm = sig.split()[1]
            self.assertEqual(classify_unsat_refutation_g30(sig), "DEGENERATE_FALSE", sig)
            mod = _wrap_module(f"{sig} := by omega", nm)
            for flag in (False, True):
                res = check_lean_source(mod, strict=True, allow_curried_refutation=flag, check_g30_polarity_junk=True)
                self.assertEqual(res.verdict, "REJECT", f"{sig} flag={flag}")
                self.assertIn("REJECT_VACUOUS_HYPOTHESIS", res.violations)

    def test_v3_parasitic_extra_or_duplicate_premise_smuggling_rejected(self) -> None:
        parasitic_sigs = [
            "theorem v3a (x y : Nat) (h1 : x < 1) (h2 : x != 0) (h3 : y = 999) : False",
            "theorem v3b (x : Nat) (P : Prop) (h1 : x < 1) (h2 : x != 0) (hP : P) : False",
            "theorem v3c (x : Nat) (h1 : x < 1) (h1_dup : x < 1) (h2 : x != 0) : False",
            "theorem v3d (x k : Int) (hlo : k <= x) (hhi : x <= k + 1) (hne0 : x != k) (hne1 : x != k + 1) (hextra : k = 77) : False",
        ]
        for sig in parasitic_sigs:
            nm = sig.split()[1]
            self.assertEqual(classify_unsat_refutation_g30(sig), "EX_FALSO_VACUITY", sig)
            mod = _wrap_module(f"{sig} := by omega", nm)
            for flag in (False, True):
                res = check_lean_source(mod, strict=True, allow_curried_refutation=flag, check_g30_polarity_junk=True)
                self.assertEqual(res.verdict, "REJECT", f"{sig} flag={flag}")
                self.assertIn("REJECT_VACUOUS_HYPOTHESIS", res.violations)

    def test_v6_uninhabited_binders_and_nezero_zero_rejected(self) -> None:
        uninh_sigs = [
            "theorem v6a (e : Empty) (h1 : 1 = 1) (h2 : 2 = 2) : False",
            "theorem v6b [NeZero 0] (x : Nat) (h1 : x < 1) (h2 : x != 0) : False",
            "theorem v6c [NeZero 0] (x : Nat) : x = x + 1",
            "theorem v6d (s : {n : Nat // n < 0}) (x : Nat) (h : x > 0) : False",
            "theorem v6e (i : Fin 0) (x : Nat) (h : x > 0) : False",
        ]
        for sig in uninh_sigs:
            nm = sig.split()[1]
            self.assertEqual(classify_unsat_refutation_g30(sig), "DEGENERATE_FALSE", sig)
            decl = f"{sig} := by omega"
            mod = _wrap_module(decl, nm)
            for flag in (False, True):
                res = check_lean_source(mod, strict=True, allow_curried_refutation=flag, check_g30_polarity_junk=True)
                self.assertEqual(res.verdict, "REJECT", f"{sig} flag={flag}")
                self.assertIn("REJECT_VACUOUS_HYPOTHESIS", res.violations)
                wits = audit_lean_declaration_g30(nm, decl, allow_curried_refutation=flag)
                self.assertTrue(any(w.taint_level == TAINT_VACUOUS for w in wits), f"G30 missed {sig}")

    def test_v7_pure_init_boolean_reflection_vacuity_caught_unconditionally(self) -> None:
        v7_sigs = [
            "theorem v7a (x : Nat) (h1 : x < 1) (h2 : (x != 0) = true) : x = 42",
            "theorem v7b (x : Nat) (h : (x == x) = false) : x = 42",
            "theorem v7c (x : Nat) (h1 : !(x == 0) = true) (h2 : (x < 1) = true) : x = 42",
            "theorem v7d (x : Nat) (h1 : decide (x < 1) = true) (h2 : decide (x = 0) = false) : x = 42",
            "theorem v7e (x : Nat) (h1 : Nat.blt x 1 = true) (h2 : Nat.beq x 0 = false) : x = 42",
        ]
        for sig in v7_sigs:
            nm = sig.split()[1]
            self.assertEqual(classify_unsat_refutation_g30(sig), "EX_FALSO_VACUITY", sig)
            decl = f"{sig} := by omega"
            mod = _wrap_module(decl, nm)
            for flag in (False, True):
                res = check_lean_source(mod, strict=True, allow_curried_refutation=flag, check_g30_polarity_junk=True)
                self.assertEqual(res.verdict, "REJECT", f"{sig} flag={flag}")
                self.assertIn("REJECT_VACUOUS_HYPOTHESIS", res.violations)
                wits = audit_lean_declaration_g30(nm, decl, allow_curried_refutation=flag)
                self.assertTrue(any(w.taint_level == TAINT_VACUOUS for w in wits), f"G30 missed {sig}")

    def test_trilogy6_and_soundness_files_pass_with_cli_flag(self) -> None:
        trilogy_src = TRILOGY6_FILE.read_text(encoding="utf-8")
        r_strict_default = check_lean_source(trilogy_src, strict=True)
        self.assertEqual(r_strict_default.verdict, "REJECT")
        r_strict_optin = check_lean_source(trilogy_src, strict=True, allow_curried_refutation=True)
        self.assertEqual(r_strict_optin.verdict, "ACCEPT", r_strict_optin.violations)

        sound_src = SOUNDNESS_FILE.read_text(encoding="utf-8")
        r_sound = check_lean_source(
            sound_src,
            strict=True,
            allow_curried_refutation=True,
            check_g30_polarity_junk=True,
        )
        self.assertEqual(r_sound.verdict, "ACCEPT", r_sound.violations)

        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = cli_main([
                "check-lean",
                "--strict",
                "--allow-curried-refutation",
                str(TRILOGY6_FILE),
            ])
        self.assertEqual(rc, 0, buf.getvalue())
        parsed = json.loads(buf.getvalue())
        self.assertEqual(parsed["verdict"], "ACCEPT")

    def test_soundness_lean_zero_axioms_kernel_compile(self) -> None:
        lean_bin = shutil.which("lean")
        if lean_bin is None:
            elan_cand = pathlib.Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean"
            if elan_cand.is_file():
                lean_bin = str(elan_cand)
        if lean_bin is None:
            self.skipTest("lean binary not installed in environment")
        proc = subprocess.run(
            [lean_bin, "--trust=0", "-DwarningAsError=true", str(SOUNDNESS_FILE)],
            capture_output=True,
            text=True,
            timeout=60,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, f"{proc.stdout}\n{proc.stderr}")
        lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
        self.assertEqual(len(lines), 19, lines)
        for ln in lines:
            self.assertIn("does not depend on any axioms", ln)
            self.assertNotIn("sorryAx", ln)
            self.assertNotIn("Classical.choice", ln)


if __name__ == "__main__":
    unittest.main()
