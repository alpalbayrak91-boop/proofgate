# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Regression tests for LeakSpec OptEqSat CI bridge fail-open hardening (LSCI-V2-D10):
1. Unknown-only bundles (no recognized stage payload keys) fail closed.
2. Qualified expected_theorems cannot be spoofed via short-name collisions.
3. Lean.trustCompiler in lean_stdout, Lean.ofReduceNat and @[csimp] in lean_source fail closed.
4. Theorem/lemma keywords inside string literals or char-literal-unmasked comments fail closed.
5. Explicit lean_stdout=None fails closed.
6. Live Lean 4.36.0 22/22 theorem sorryAx-free receipt verified.
"""
from __future__ import annotations

import ast
import json
import os
import pathlib
import shutil
import subprocess
import unittest

import proofgate.leakspec_opteqsat_v20_hardened_ci_bridge as bridge

KEY_32B = b"0123456789abcdef0123456789abcdef"
CLEAN_LEAN = (
    "set_option autoImplicit false" + chr(10)
    + "theorem clean_ok (n : Nat) : n = n := rfl" + chr(10)
)
_ELAN_LEAN = pathlib.Path.home() / ".elan" / "bin" / "lean"
LEAN_BIN = shutil.which("lean") or (str(_ELAN_LEAN) if _ELAN_LEAN.exists() else None)
REQUIRE_LEAN = os.environ.get("PROOFGATE_REQUIRE_LEAN_TESTS", "0") == "1"


class TestLeakSpecOptEqSatV20FailOpenD10(unittest.TestCase):
    def test_01_d10_fail_open_bypasses_all_reject(self) -> None:
        direct_cases = {
            "D10_1_unknown_only_bundle": {"unknown_key": "bypass"},
            "D10_2_qualified_theorem_short_name_spoof": {
                "lean_source": CLEAN_LEAN,
                "lean_exit_code": 0,
                "lean_stdout": "'EvilFake.ville_factor_pos' does not depend on any axioms" + chr(10),
                "expected_theorems": ["ProofGateLeakSpecOptEqSatV20.ville_factor_pos"],
            },
            "D10_3_lean_stdout_trustCompiler": {
                "lean_source": CLEAN_LEAN,
                "lean_exit_code": 0,
                "lean_stdout": "'clean_ok' does not depend on any axioms" + chr(10) + "info: Lean.trustCompiler enabled" + chr(10),
            },
            "D10_4_lean_src_ofReduceNat": {
                "lean_source": "theorem t (n : Nat) : n = n := by have _ := Lean.ofReduceNat; rfl" + chr(10),
            },
            "D10_5_lean_src_csimp": {
                "lean_source": "@[csimp] theorem t (n : Nat) : n = n := rfl" + chr(10),
            },
            "D10_6_theorem_inside_string_only": {
                "lean_source": 'def decoy : String := "theorem fake : True := trivial"' + chr(10),
            },
            "D10_7_lean_stdout_none_explicit": {
                "lean_source": CLEAN_LEAN,
                "lean_exit_code": 0,
                "lean_stdout": None,
            },
            "D10_8_char_literal_quote_comment_bypass": {
                "lean_source": "def q : Char := '" + chr(34) + "'" + chr(10) + "/- theorem fake : True := trivial -/" + chr(10),
            },
        }
        for label, bundle in direct_cases.items():
            with self.subTest(case=label):
                res = bridge.run_joint_leakspec_opteqsat_v20_pipeline(
                    bundle, hmac_key=KEY_32B, require_explicit_key=True
                )
                self.assertEqual(res["verdict"], "REJECT")
                self.assertEqual(res["gate_score_bps"], -26000)
                sarif = bridge.export_joint_multi_run_sarif_v210_v2(res)
                total_sarif = len(sarif["runs"][0]["results"]) + len(sarif["runs"][1]["results"])
                self.assertGreaterEqual(total_sarif, 1)
                self.assertNotIn(chr(36), json.dumps(sarif))

    def test_02_clean_qualified_theorem_and_selftest_accept(self) -> None:
        r_qual = bridge.run_joint_leakspec_opteqsat_v20_pipeline(
            {
                "lean_source": CLEAN_LEAN,
                "lean_exit_code": 0,
                "lean_stderr": "",
                "lean_stdout": "'ProofGateLeakSpecOptEqSatV20.ville_factor_pos' depends on axioms: [propext, Quot.sound]" + chr(10),
                "expected_theorems": ["ProofGateLeakSpecOptEqSatV20.ville_factor_pos"],
            },
            hmac_key=KEY_32B,
            require_explicit_key=True,
        )
        self.assertEqual(r_qual["verdict"], "ACCEPT")
        self.assertGreaterEqual(r_qual["gate_score_bps"], 5200)

        r_self = bridge.run_joint_leakspec_opteqsat_v20_pipeline(
            {}, hmac_key=KEY_32B, require_explicit_key=True, allow_selftest_defaults=True
        )
        self.assertEqual(r_self["verdict"], "ACCEPT")

    def test_03_hygiene_and_live_lean_22_theorems_zero_sorryax(self) -> None:
        self_txt = pathlib.Path(__file__).resolve().read_text(encoding="utf-8")
        self.assertEqual(self_txt.count(chr(36)), 0)
        n_assert = sum(1 for n in ast.walk(ast.parse(self_txt)) if isinstance(n, ast.Assert))
        self.assertEqual(n_assert, 0)
        if not REQUIRE_LEAN:
            self.skipTest("Set PROOFGATE_REQUIRE_LEAN_TESTS=1 to run live Lean 22/22 sorryAx audit")
        if not LEAN_BIN:
            self.fail("lean binary required when PROOFGATE_REQUIRE_LEAN_TESTS=1")
        formal_file = pathlib.Path(__file__).resolve().parents[1] / "formal" / "ProofGateLeakSpecOptEqSatV20Soundness.lean"
        res = subprocess.run(
            [LEAN_BIN, "--trust=0", "-DwarningAsError=true", str(formal_file)],
            capture_output=True,
            text=True,
            timeout=120,
            check=False,
        )
        self.assertEqual(res.returncode, 0, f"Lean compile failed: {res.stderr}")
        audit = bridge.audit_solver_execution_fail_closed({
            "lean_exit_code": res.returncode,
            "lean_timed_out": False,
            "lean_stderr": res.stderr,
            "lean_stdout": res.stdout,
        })
        self.assertEqual(audit["verdict"], "ACCEPT")
        self.assertEqual(audit["verified_theorem_count"], 22)
        self.assertNotIn("sorryAx", res.stdout)


if __name__ == "__main__":
    unittest.main()
