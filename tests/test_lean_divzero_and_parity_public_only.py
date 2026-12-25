# SPDX-License-Identifier: MIT
"""Lean 4 calibration regressions: PG-G30-JUNK-DIVZERO + check-parity-v8 --public-only."""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from proofgate.decl_axiom_parity_v8_hardened_gate import verify_proof_decl_axiom_parity_v8
from proofgate.lean_gate import check_lean_source

REPO_ROOT = Path(__file__).resolve().parents[1]


class TestLeanDivZeroAndParityPublicOnly(unittest.TestCase):
    def test_divzero_accepts_one_le_q_guarded_div_in_header_and_body(self) -> None:
        src = """
set_option autoImplicit false

theorem h_header_ge1 (q : Nat) (hq : 1 ≤ q) : (9 + q - 1) / q ≤ 9 := by
  omega

theorem h_body_forall_ge1 (d d0 : Int) (c : Int -> Nat) : d = d0 -> c d ≤ 10 := by
  have hcd_mult : ∀ q : ℕ, 1 ≤ q → d = (q : ℤ) * d0 → c d + 1 ≤ (9 + q - 1) / q := by
    intro q hq _
    omega
  intro _
  omega

theorem h_body_tonat_ge2 (qZ : Int) (hq_ge2 : 2 ≤ qZ) : True := by
  have hq2 : 2 ≤ qZ := hq_ge2
  let q : ℕ := Int.toNat qZ
  have htot : (9 + q - 1) / q ≤ 9 := by omega
  trivial

#print axioms h_header_ge1
#print axioms h_body_forall_ge1
#print axioms h_body_tonat_ge2
"""
        res = check_lean_source(src, strict=True, check_g30_polarity_junk=True, check_v134_setoption=True)
        self.assertNotIn("REJECT_PG_G30_JUNK_DIVZERO", res.violations)
        self.assertNotIn("REJECT_G30_JUNK_VALUE", res.violations)
        self.assertEqual(res.verdict, "ACCEPT")

    def test_divzero_accepts_rat_den_and_rejects_non_rat_den(self) -> None:
        ok_src = """
set_option autoImplicit false

theorem cast_scaleToZ {L : ℕ} {q : ℚ} (hdvd : q.den ∣ L) : (L / q.den : ℕ) ≤ L := by
  have hL : (L : ℚ) = (q.den : ℚ) * ((L / q.den : ℕ) : ℚ) := by
    rfl
  omega

#print axioms cast_scaleToZ
"""
        res_ok = check_lean_source(ok_src, strict=True, check_g30_polarity_junk=True)
        self.assertNotIn("REJECT_PG_G30_JUNK_DIVZERO", res_ok.violations)
        self.assertEqual(res_ok.verdict, "ACCEPT")

        bad_src = """
set_option autoImplicit false

structure Box where
  den : Nat

theorem bad_struct_den (L : Nat) (s : Box) : L / s.den ≤ L := by
  omega

#print axioms bad_struct_den
"""
        res_bad = check_lean_source(bad_src, strict=True, check_g30_polarity_junk=True)
        self.assertIn("REJECT_PG_G30_JUNK_DIVZERO", res_bad.violations)
        self.assertEqual(res_bad.verdict, "REJECT")

    def test_divzero_still_rejects_unguarded_negated_and_shadowed(self) -> None:
        neg_src = """
set_option autoImplicit false

theorem bad_neg_guard : ∀ q : ℕ, ¬(1 ≤ q) → (9 + q - 1) / q ≤ 9 := by
  intro q _
  omega

#print axioms bad_neg_guard
"""
        res_neg = check_lean_source(neg_src, strict=True, check_g30_polarity_junk=True)
        self.assertIn("REJECT_PG_G30_JUNK_DIVZERO", res_neg.violations)

        shadow_src = """
set_option autoImplicit false

theorem bad_shadow (q : Nat) (hq : 1 ≤ q) : (fun q : Nat => 10 / q) 0 = 0 := by
  rfl

#print axioms bad_shadow
"""
        res_shadow = check_lean_source(shadow_src, strict=True, check_g30_polarity_junk=True)
        self.assertIn("REJECT_PG_G30_JUNK_DIVZERO", res_shadow.violations)

    def test_set_option_linter_unused_simp_args_false_remains_rejected(self) -> None:
        src = """
set_option autoImplicit false
set_option linter.unusedSimpArgs false

theorem t_ok (q : Nat) (hq : 1 ≤ q) : (9 + q - 1) / q ≤ 9 := by
  omega

#print axioms t_ok
"""
        res = check_lean_source(src, strict=True, check_g30_polarity_junk=True, check_v134_setoption=True)
        self.assertEqual(res.verdict, "REJECT")
        self.assertIn("PG_SETOPT_FORBIDDEN_PREFIX", res.violations)
        self.assertIn("REJECT_OPTION_OVERRIDE_BYPASS", res.violations)
        self.assertNotIn("REJECT_PG_G30_JUNK_DIVZERO", res.violations)

    def _build_15_public_13_private_fixture(self) -> tuple[str, str]:
        lines = ["namespace Demo"]
        for i in range(1, 14):
            lines.append(f"private lemma p_{i} : True := trivial")
        for i in range(1, 16):
            lines.append(f"theorem t_{i} : True := trivial")
        lines.append("end Demo")
        stdout = "\n".join(
            f"'Demo.t_{i}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            for i in range(1, 16)
        ) + "\n"
        return "\n".join(lines) + "\n", stdout

    def test_parity_v8_15_public_13_private_default_vs_public_only(self) -> None:
        src, stdout = self._build_15_public_13_private_fixture()

        res_default = verify_proof_decl_axiom_parity_v8(src, stdout, 15)
        self.assertFalse(res_default.passed)
        self.assertEqual(res_default.verdict, "REJECT")
        self.assertEqual(res_default.actual_theorem_count, 28)
        self.assertEqual(res_default.matched_receipt_count, 15)
        self.assertEqual(len(res_default.unprinted_theorems), 13)

        res_pub = verify_proof_decl_axiom_parity_v8(src, stdout, 15, public_only=True)
        self.assertTrue(res_pub.passed)
        self.assertEqual(res_pub.verdict, "ACCEPT")
        self.assertEqual(res_pub.actual_theorem_count, 15)
        self.assertEqual(res_pub.matched_receipt_count, 15)
        self.assertEqual(res_pub.coverage_bps, 10000)
        self.assertEqual(res_pub.score_bps, 20000)
        self.assertEqual(len(res_pub.private_theorems), 13)
        self.assertEqual(res_pub.unprinted_theorems, ())

        with tempfile.TemporaryDirectory() as td:
            p_lean = Path(td) / "Demo.lean"
            p_log = Path(td) / "axioms.log"
            p_lean.write_text(src, encoding="utf-8")
            p_log.write_text(stdout, encoding="utf-8")

            cp_def = subprocess.run(
                [sys.executable, "-m", "proofgate.cli", "check-parity-v8", str(p_lean), "--axioms-stdout", str(p_log), "--expected-count", "15", "--format", "json"],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
            )
            self.assertEqual(cp_def.returncode, 1)
            self.assertEqual(json.loads(cp_def.stdout)["verdict"], "REJECT")

            cp_pub = subprocess.run(
                [sys.executable, "-m", "proofgate.cli", "check-parity-v8", str(p_lean), "--axioms-stdout", str(p_log), "--expected-count", "15", "--public-only", "--format", "json"],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
            )
            self.assertEqual(cp_pub.returncode, 0, cp_pub.stderr)
            payload = json.loads(cp_pub.stdout)
            self.assertEqual(payload["verdict"], "ACCEPT")
            self.assertEqual(payload["matched_receipt_count"], 15)
            self.assertEqual(payload["actual_theorem_count"], 15)

    def test_parity_v8_public_only_rejects_unused_private_source_escape(self) -> None:
        src = """
namespace Demo
private lemma unused_cheat : False := by sorry
theorem t_ok : True := trivial
end Demo
"""
        stdout = "'Demo.t_ok' does not depend on any axioms\n"
        res = verify_proof_decl_axiom_parity_v8(src, stdout, 1, public_only=True)
        self.assertFalse(res.passed)
        self.assertEqual(res.verdict, "REJECT")
        codes = {f["code"] for f in res.findings}
        self.assertIn("PG-PARITY-SRC-SORRY", codes)

        src_ax = """
namespace Demo
axiom hidden_ax : False
private lemma unused_ax : False := hidden_ax
theorem t_ok : True := trivial
end Demo
"""
        res_ax = verify_proof_decl_axiom_parity_v8(src_ax, stdout, 1, public_only=True)
        self.assertFalse(res_ax.passed)
        self.assertIn("PG-PARITY-SRC-CUSTOM-AXIOM", {f["code"] for f in res_ax.findings})

    def test_parity_v8_public_only_rejects_unused_private_bad_receipt_and_documents_unprinted_boundary(self) -> None:
        src = """
namespace Demo
private lemma unused_helper : True := trivial
theorem t_ok : True := trivial
end Demo
"""
        # 1. If stdout contains a tainted receipt for the unused private lemma, D40 still rejects even with public_only=True.
        tainted_stdout = (
            "'Demo.t_ok' does not depend on any axioms\n"
            "'_private.Demo.0.Demo.unused_helper' depends on axioms: [CustomBadAx]\n"
        )
        res_tainted = verify_proof_decl_axiom_parity_v8(
            src, tainted_stdout, 1, strict_phantom_receipts=False, public_only=True
        )
        self.assertFalse(res_tainted.passed)
        self.assertIn("PG-PARITY-PHANTOM-CUSTOM-AX:CustomBadAx", {f["code"] for f in res_tainted.findings})

        # 2. If unused_helper has no source escape and no stdout receipt, public_only=True audits public parity only (ACCEPT),
        #    whereas default public_only=False fails closed (REJECT, PG-PARITY-MISSING-PRINT-AXIOMS).
        clean_pub_stdout = "'Demo.t_ok' does not depend on any axioms\n"
        res_pub = verify_proof_decl_axiom_parity_v8(src, clean_pub_stdout, 1, public_only=True)
        self.assertTrue(res_pub.passed)
        res_default = verify_proof_decl_axiom_parity_v8(src, clean_pub_stdout, 1, public_only=False)
        self.assertFalse(res_default.passed)
        self.assertIn("PG-PARITY-MISSING-PRINT-AXIOMS", {f["code"] for f in res_default.findings})


if __name__ == "__main__":
    unittest.main()
