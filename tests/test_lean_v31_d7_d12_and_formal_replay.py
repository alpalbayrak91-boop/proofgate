# SPDX-License-Identifier: MIT
"""Zero-dependency unittest suite for LeanGate v3.1.0 (D7..D12 closure) & CI Lean 4.36.0 formal replay."""
from __future__ import annotations

import os
from pathlib import Path
import shutil
import subprocess
import unittest

from proofgate.lean_v3_hardened_gate import check_lean_source_v3


REPO_ROOT = Path(__file__).resolve().parent.parent
HDR = "set_option autoImplicit false\n"


def _find_lean_binary() -> str | None:
    found = shutil.which("lean")
    if found:
        return found
    elan_lean = Path.home() / ".elan" / "bin" / "lean"
    if elan_lean.is_file():
        return str(elan_lean)
    return None


class TestLeanGateV31D7D12Closure(unittest.TestCase):
    def _audit(self, src: str):
        return check_lean_source_v3(
            src,
            strict=True,
            check_g30_junk_guards=True,
            check_g30_polarity_junk=True,
            require_all_print_axioms=True,
        )

    def test_d7_empty_inductive_vacuity_rejected(self) -> None:
        src = HDR + (
            "inductive MyEmpty : Prop where\n\n"
            "theorem d7_bypass (h : MyEmpty) : 0 = 1 := nomatch h\n"
            "#print axioms d7_bypass\n"
        )
        res = self._audit(src)
        self.assertEqual(res.verdict, "REJECT")
        self.assertIn("REJECT_UNINHABITED_ALIAS_VACUITY", res.violations)

    def test_d8_structure_uninhabited_field_vacuity_rejected(self) -> None:
        src = HDR + (
            "structure BotBox : Prop where\n"
            "  proof : False\n\n"
            "theorem d8_bypass (b : BotBox) : 0 = 1 := False.elim b.proof\n"
            "#print axioms d8_bypass\n"
        )
        res = self._audit(src)
        self.assertEqual(res.verdict, "REJECT")
        self.assertIn("REJECT_UNINHABITED_ALIAS_VACUITY", res.violations)

    def test_d9_multiline_variable_vacuity_rejected(self) -> None:
        src = HDR + (
            "section S\n"
            "variable\n"
            "  (h : False)\n"
            "include h\n"
            "theorem d9_bypass : 0 = 1 := False.elim h\n"
            "#print axioms d9_bypass\n"
            "end S\n"
        )
        res = self._audit(src)
        self.assertEqual(res.verdict, "REJECT")
        self.assertIn("REJECT_SECTION_VARIABLE_VACUITY", res.violations)

    def test_d10_open_in_same_line_macro_and_run_tac_rejected(self) -> None:
        src_macro = HDR + (
            'open Nat in macro "evil_triv" : tactic => `(tactic| exact rfl)\n\n'
            "theorem d10_bypass : 1 = 1 := by evil_triv\n"
            "#print axioms d10_bypass\n"
        )
        res = self._audit(src_macro)
        self.assertEqual(res.verdict, "REJECT")
        self.assertIn("REJECT_METAPROG_ESCAPE_SURFACE", res.violations)

        src_runtac = HDR + (
            "theorem d10b : 1 = 1 := by\n"
            "  run_tac pure ()\n"
            "#print axioms d10b\n"
        )
        res2 = self._audit(src_runtac)
        self.assertEqual(res2.verdict, "REJECT")
        self.assertIn("REJECT_METAPROG_ESCAPE_SURFACE", res2.violations)

    def test_d11_int_tmod_and_fmod_zero_rejected(self) -> None:
        for fn_name in ("Int.tmod", "Int.fmod"):
            src = HDR + (
                f"theorem d11_bypass (a : Int) : {fn_name} a 0 = a := by simp\n"
                "#print axioms d11_bypass\n"
            )
            res = self._audit(src)
            self.assertEqual(res.verdict, "REJECT", msg=fn_name)
            self.assertIn("REJECT_G30_PREFIX_DIVZERO", res.violations, msg=fn_name)

    def test_d12_hmod_zero_rejected(self) -> None:
        src = HDR + (
            "theorem d12_bypass (a : Nat) : HMod.hMod a 0 = a := Nat.mod_zero a\n"
            "#print axioms d12_bypass\n"
        )
        res = self._audit(src)
        self.assertEqual(res.verdict, "REJECT")
        self.assertIn("REJECT_G30_PREFIX_DIVZERO", res.violations)

    def test_zero_false_positives_on_inhabited_types_and_guarded_mod(self) -> None:
        src = HDR + (
            "inductive NonEmptyColor where\n"
            "  | red\n"
            "  | blue\n\n"
            "structure GoodBox where\n"
            "  val : Nat\n\n"
            "section CleanS\n"
            "variable\n"
            "  (n : Nat)\n"
            "theorem clean_thm (b : GoodBox) (c : NonEmptyColor) : b.val + n = n + b.val := by\n"
            "  cases c <;> exact Nat.add_comm b.val n\n"
            "#print axioms clean_thm\n"
            "end CleanS\n"
        )
        res = self._audit(src)
        self.assertEqual(res.verdict, "ACCEPT", msg=f"Unexpected violations: {res.violations}")

    def test_formal_lean_v3_soundness_files_replay(self) -> None:
        lean_bin = _find_lean_binary()
        require_lean = os.environ.get("PROOFGATE_REQUIRE_LEAN_TESTS") == "1"
        if lean_bin is None:
            if require_lean:
                self.fail("PROOFGATE_REQUIRE_LEAN_TESTS=1 but lean binary was not found")
            self.skipTest("lean binary not installed in this environment")

        formal_files = (
            "formal/ProofGateLeanV3HardenedSoundness.lean",
            "formal/ProofGateCliCheckLeanV3Soundness.lean",
            "formal/ProofGateLeanV31D7D12Soundness.lean",
        )
        for rel in formal_files:
            fpath = REPO_ROOT / rel
            self.assertTrue(fpath.is_file(), msg=f"Missing formal proof: {rel}")
            proc = subprocess.run(
                [lean_bin, "--trust=0", "-DwarningAsError=true", str(fpath)],
                capture_output=True,
                text=True,
                timeout=120,
            )
            self.assertEqual(
                proc.returncode,
                0,
                msg=f"{rel} failed lean --trust=0 -DwarningAsError=true:\n{proc.stdout}\n{proc.stderr}",
            )
            self.assertNotIn("sorryAx", proc.stdout + proc.stderr, msg=f"sorryAx in {rel}")


if __name__ == "__main__":
    unittest.main()
