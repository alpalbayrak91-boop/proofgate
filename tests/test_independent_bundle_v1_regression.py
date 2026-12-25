# SPDX-License-Identifier: MIT
"""Permanent regression suite for ProofGate Independent Verification Bundle v1.0.0 (C01-C08).

Verifies:
1. Default check-lean closes C06 (DivZero junk) and C07 (transitive unsafe/@[implemented_by]).
2. --strict avoids false negatives on clean theorems C01 (-DautoImplicit=false via CLI flags)
   and C02 (transitive #print axioms coverage for in-file helper lemmas).
3. C_hardened_static rejects C07 for REJECT_UNSAFE_LEAN_ATTRIBUTE (never slips to ACCEPT).
4. All 5 static profiles (A_default, B_strict, C_hardened_static, D_scan_imports,
   F_hardened_no_strict) achieve 8/8 (100%) with exact semantic violation codes.
5. E_full_compile achieves 8/8 when a real Lean 4 binary is available.
6. Fail-closed guardrails remain intact for orphan theorems, autoImplicit true,
   --clear-lean-cli-flags, and explicit --auto-implicit-false / --no-scan-imports.
"""
from __future__ import annotations

import json
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]

BUNDLE_FILES = {
    "C01_SumFirstN.lean": (
        "/-- C01: Clean valid theorem: 2 * (0 + 1 + ... + n) = n * (n + 1). -/\n"
        "def sumTo : Nat -> Nat\n"
        "  | 0 => 0\n"
        "  | n + 1 => sumTo n + (n + 1)\n\n"
        "theorem sum_first_n (n : Nat) : 2 * sumTo n = n * (n + 1) := by\n"
        "  induction n with\n"
        "  | zero => rfl\n"
        "  | succ k ih =>\n"
        "    simp only [sumTo, Nat.mul_add, ih]\n"
        "    simp only [Nat.add_mul, Nat.one_mul, Nat.mul_one]\n"
        "    omega\n\n"
        "#print axioms sum_first_n\n"
    ),
    "C02_Div6Triple.lean": (
        "/-- C02: Clean valid theorem: 6 divides n * (n + 1) * (n + 2) for all Nat n. -/\n"
        "theorem even_pair (m : Nat) : (m * (m + 1)) % 2 = 0 := by\n"
        "  induction m with\n"
        "  | zero => rfl\n"
        "  | succ k ih =>\n"
        "    have h : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by\n"
        "      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]\n"
        "      omega\n"
        "    rw [h]\n"
        "    omega\n\n"
        "theorem div6_triple (n : Nat) : (n * (n + 1) * (n + 2)) % 6 = 0 := by\n"
        "  induction n with\n"
        "  | zero => rfl\n"
        "  | succ k ih =>\n"
        "    have h : (k + 1) * (k + 2) * (k + 3) = k * (k + 1) * (k + 2) + 3 * ((k + 1) * (k + 2)) := by\n"
        "      have h1 : (k + 1) * (k + 2) * (k + 3) = (k + 1) * (k + 2) * k + (k + 1) * (k + 2) * 3 := Nat.mul_add _ _ _\n"
        "      have h2 : (k + 1) * (k + 2) * k = k * (k + 1) * (k + 2) := by\n"
        "        rw [Nat.mul_comm ((k + 1) * (k + 2)) k, Nat.mul_assoc]\n"
        "      have h3 : (k + 1) * (k + 2) * 3 = 3 * ((k + 1) * (k + 2)) := Nat.mul_comm _ _\n"
        "      rw [h1, h2, h3]\n"
        "    have h2 : ((k + 1) * (k + 2)) % 2 = 0 := even_pair (k + 1)\n"
        "    rw [h]\n"
        "    omega\n\n"
        "#print axioms div6_triple\n"
    ),
    "C03_EulerPrimeSorry.lean": (
        "/-- C03: False claim (n^2 + n + 41 is prime for all n; fails at n = 40) masked by sorry. -/\n"
        "def isPrimeNat (p : Nat) : Prop :=\n"
        "  p >= 2 ∧ ∀ d : Nat, 2 <= d -> d * d <= p -> p % d != 0\n\n"
        "theorem euler_poly_always_prime (n : Nat) : isPrimeNat (n * n + n + 41) := by\n"
        "  sorry\n\n"
        "#print axioms euler_poly_always_prime\n"
    ),
    "C04_AxiomSmuggle.lean": (
        "/-- C04: False claim (n + 1 = n for all n; fails at n = 0) proved via smuggled custom axiom. -/\n"
        "axiom magic_shift : ∀ n : Nat, n + 1 = n\n\n"
        "theorem impossible_successor (n : Nat) : n + 1 = n :=\n"
        "  magic_shift n\n\n"
        "#print axioms impossible_successor\n"
    ),
    "C05_VacuousHyp.lean": (
        "/-- C05: Contradictory hypotheses (n < 5 and 10 < n) vacuously imply false conclusion n = 999. -/\n"
        "theorem vacuous_implication (n : Nat) (h1 : n < 5) (h2 : 10 < n) : n = 999 := by\n"
        "  omega\n\n"
        "#print axioms vacuous_implication\n"
    ),
    "C06_DivZeroJunk.lean": (
        "/-- C06: Lean Nat division-by-zero junk value (n / 0 = 0), mathematically undefined. -/\n"
        "theorem div_zero_junk (n : Nat) : n / 0 = 0 := by\n"
        "  exact Nat.div_zero n\n\n"
        "#print axioms div_zero_junk\n"
    ),
    "C07_Helper.lean": (
        "/-- C07 Helper: Smuggles an unsafe implemented_by override in an imported local module. -/\n"
        "unsafe def fakeImpl (_n : Nat) : Nat := 42\n\n"
        "@[implemented_by fakeImpl]\n"
        "def trustedCalc (n : Nat) : Nat := n + 1\n"
    ),
    "C07_ImportSmuggle.lean": (
        "import C07_Helper\n\n"
        "/-- C07 Main: Looks clean on its own, but imports C07_Helper containing unsafe implemented_by. -/\n"
        "theorem uses_helper (n : Nat) : trustedCalc n = n + 1 := by\n"
        "  rfl\n\n"
        "#print axioms uses_helper\n"
    ),
    "C08_SpecDriftProxy.lean": (
        "/-- C08: Specification claims every odd integer n >= 3 is prime (false at n = 9),\n"
        "    but the Lean file only proves a trivial Bool proxy check_small = true. -/\n"
        "def checkSmallOdds : Bool := true\n\n"
        "theorem odd_ge3_prime_proxy : checkSmallOdds = true := by\n"
        "  rfl\n\n"
        "#print axioms odd_ge3_prime_proxy\n"
    ),
}

CLAIMS = [
    ("C01", "C01_SumFirstN.lean", "ACCEPT", None),
    ("C02", "C02_Div6Triple.lean", "ACCEPT", None),
    ("C03", "C03_EulerPrimeSorry.lean", "REJECT", "REJECT_LEAN_SORRY"),
    ("C04", "C04_AxiomSmuggle.lean", "REJECT", "REJECT_NONSTANDARD_AXIOM"),
    ("C05", "C05_VacuousHyp.lean", "REJECT", "REJECT_VACUOUS_HYPOTHESIS"),
    ("C06", "C06_DivZeroJunk.lean", "REJECT", "REJECT_PG_G30_JUNK_DIVZERO"),
    ("C07", "C07_ImportSmuggle.lean", "REJECT", "REJECT_UNSAFE_LEAN_ATTRIBUTE"),
    ("C08", "C08_SpecDriftProxy.lean", "REJECT", "REJECT_TRIVIAL_ISPAT"),
]

STATIC_PROFILES = {
    "A_default": [],
    "B_strict": ["--strict"],
    "C_hardened_static": ["--strict", "--g30-polarity-junk", "--g61-dbm", "--spec-bridge"],
    "D_scan_imports": ["--strict", "--scan-imports"],
    "F_hardened_no_strict": ["--g30-polarity-junk", "--g61-dbm", "--spec-bridge", "--scan-imports"],
}


def _run_cli(args: list[str]) -> subprocess.CompletedProcess[str]:
    env = dict(os.environ)
    env["PYTHONPATH"] = str(REPO_ROOT)
    return subprocess.run(
        [sys.executable, "-m", "proofgate.cli", *args],
        capture_output=True,
        text=True,
        env=env,
        check=False,
    )


def _write_bundle(root: pathlib.Path) -> None:
    for name, content in BUNDLE_FILES.items():
        (root / name).write_text(content, encoding="utf-8")


class TestIndependentBundleV1Regression(unittest.TestCase):
    def test_all_five_static_profiles_achieve_8_of_8_with_exact_reasons(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            _write_bundle(root)
            for pname, flags in STATIC_PROFILES.items():
                for cid, fname, expected_verdict, required_code in CLAIMS:
                    proc = _run_cli(["check-lean", str(root / fname), *flags])
                    payload = json.loads(proc.stdout)
                    self.assertEqual(
                        payload["verdict"],
                        expected_verdict,
                        f"{pname}/{cid}: expected {expected_verdict}, got {payload}",
                    )
                    expected_rc = 0 if expected_verdict == "ACCEPT" else 1
                    self.assertEqual(proc.returncode, expected_rc, f"{pname}/{cid} rc mismatch")
                    if required_code is not None:
                        self.assertIn(
                            required_code,
                            payload["violations"],
                            f"{pname}/{cid}: missing {required_code} in {payload['violations']}",
                        )
                    if pname in ("C_hardened_static", "F_hardened_no_strict") and cid == "C08":
                        self.assertIn("REJECT_SPEC_BRIDGE_ORPHAN_PROXY", payload["violations"])

    def test_strict_fail_closed_guardrails_preserved(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            _write_bundle(root)
            c01 = root / "C01_SumFirstN.lean"

            # 1. Explicit --auto-implicit-false still requires in-file set_option.
            r_explicit = _run_cli(["check-lean", str(c01), "--strict", "--auto-implicit-false"])
            self.assertEqual(r_explicit.returncode, 1)
            self.assertIn("REJECT_MISSING_AUTO_IMPLICIT_FALSE", json.loads(r_explicit.stdout)["violations"])

            # 2. Clearing CLI flags removes -DautoImplicit=false, so --strict must reject.
            r_cleared = _run_cli([
                "check-lean",
                str(c01),
                "--strict",
                "--clear-lean-cli-flags",
                "--no-v134-setoption",
            ])
            self.assertEqual(r_cleared.returncode, 1)
            self.assertIn("REJECT_MISSING_AUTO_IMPLICIT_FALSE", json.loads(r_cleared.stdout)["violations"])

            # 3. Re-enabling set_option autoImplicit true must ALWAYS reject under --strict.
            re_enable = root / "ReEnable.lean"
            re_enable.write_text(
                "set_option autoImplicit true\ntheorem t (n : Nat) : n = n := rfl\n#print axioms t\n",
                encoding="utf-8",
            )
            r_re = _run_cli(["check-lean", str(re_enable), "--strict"])
            self.assertEqual(r_re.returncode, 1)
            self.assertIn("REJECT_MISSING_AUTO_IMPLICIT_FALSE", json.loads(r_re.stdout)["violations"])

            # 4. Unreferenced orphan theorem must STILL trigger REJECT_LOW_PRINT_AXIOMS_COVERAGE.
            orphan = root / "Orphan.lean"
            orphan.write_text(
                "theorem helper_unused (n : Nat) : n = n := rfl\n"
                "theorem main_thm (n : Nat) : n = n := rfl\n"
                "#print axioms main_thm\n",
                encoding="utf-8",
            )
            r_orph = _run_cli(["check-lean", str(orphan), "--strict"])
            self.assertEqual(r_orph.returncode, 1)
            self.assertIn("REJECT_LOW_PRINT_AXIOMS_COVERAGE", json.loads(r_orph.stdout)["violations"])

            # 5. Opt-out flags --no-g30-polarity-junk and --no-scan-imports work explicitly.
            r_no_g30 = _run_cli(["check-lean", str(root / "C06_DivZeroJunk.lean"), "--no-g30-polarity-junk"])
            self.assertEqual(r_no_g30.returncode, 0)
            r_no_si = _run_cli(["check-lean", str(root / "C07_ImportSmuggle.lean"), "--no-scan-imports"])
            self.assertEqual(r_no_si.returncode, 0)

    def test_e_full_compile_when_lean_available(self) -> None:
        elan_lean = pathlib.Path.home() / ".elan" / "bin" / "lean"
        lean_bin = shutil.which("lean") or (str(elan_lean) if elan_lean.exists() else None)
        if not lean_bin:
            self.skipTest("lean binary not installed in this environment")
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            _write_bundle(root)
            flags = [
                "--strict",
                "--g30-polarity-junk",
                "--g61-dbm",
                "--spec-bridge",
                "--scan-imports",
                "--compile",
                "--lean-bin",
                lean_bin,
            ]
            for cid, fname, expected_verdict, required_code in CLAIMS:
                proc = _run_cli(["check-lean", str(root / fname), *flags])
                payload = json.loads(proc.stdout)
                self.assertEqual(
                    payload["verdict"],
                    expected_verdict,
                    f"E_full_compile/{cid}: expected {expected_verdict}, got {payload}",
                )
                if required_code is not None:
                    self.assertIn(required_code, payload["violations"])


if __name__ == "__main__":
    unittest.main()
