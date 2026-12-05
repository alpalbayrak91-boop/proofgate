# SPDX-License-Identifier: MIT
"""EYLEM-770-12010950: Regression gate for formal/ProofGateInv11V2ZaehClosureSoundness.lean.

Verifies Pure-Init classification, static hygiene (warningAsError, autoImplicit false,
zero ASCII 36, zero sorry/admit, 18/18 public theorem #print axioms declarations),
and live Lean 4 --trust=0 + leanchecker replay when Lean is installed.
"""
from __future__ import annotations

import os
from pathlib import Path
import unittest

from tests.test_lean_formal_replay import (
    classify_formal_lean_file,
    discover_lean_binaries,
    resolve_lean_declarations,
    strip_lean_comments_and_strings,
    verify_formal_lean_file_trust0,
)

REPO_ROOT = Path(__file__).resolve().parents[1]
TARGET_LEAN = REPO_ROOT / "formal" / "ProofGateInv11V2ZaehClosureSoundness.lean"

EXPECTED_PUBLIC_THEOREMS: tuple[str, ...] = (
    "ProofGateInv11V2.t01_unwrap_scoped_exposes_leaf",
    "ProofGateInv11V2.t02_include_in_prefix_captured",
    "ProofGateInv11V2.t03_core_type_fixed_point",
    "ProofGateInv11V2.t04_abbrev_alias_reaches_core",
    "ProofGateInv11V2.t05_backward_attr_instance_caught",
    "ProofGateInv11V2.t06_missing_autoimplicit_false_rejected",
    "ProofGateInv11V2.t07_explicit_disable_without_reenable_passes",
    "ProofGateInv11V2.t08_combine_v2_clean_iff",
    "ProofGateInv11V2.t09_combine_v2_assoc",
    "ProofGateInv11V2.t10_audit_v2_clean_iff_all_false",
    "ProofGateInv11V2.t11_corpus_v2_clean_iff_forall",
    "ProofGateInv11V2.t12_single_tainted_v2_rejects_corpus",
    "ProofGateInv11V2.t13_score_v2_noncompensatory_gap",
    "ProofGateInv11V2.t14_score_v2_monotone_clean",
    "ProofGateInv11V2.t15_tri_gate_soundness_and_noncomp",
    "ProofGateInv11V2.t16_cli_non_preemption",
    "ProofGateInv11V2.t17_cli_fail_closed_exit",
    "ProofGateInv11V2.t18_live_12bypasses_closure_witness",
)


class TestProofGateInv11V2ZaehClosureSoundness(unittest.TestCase):
    def test_01_file_exists_and_is_pure_init_hygienic(self) -> None:
        self.assertTrue(TARGET_LEAN.is_file(), f"Missing {TARGET_LEAN}")
        info = classify_formal_lean_file(TARGET_LEAN)
        self.assertTrue(info["is_pure_init"])
        self.assertEqual(info["imports"], [])
        self.assertFalse(info["has_sorry_token"])
        self.assertFalse(info["has_unsafe_directive"])
        self.assertEqual(info["ascii36_count"], 0)
        self.assertEqual(Path(__file__).read_bytes().count(36), 0)

    def test_02_strict_options_and_all_18_public_theorems_have_print_axioms(self) -> None:
        src = TARGET_LEAN.read_text(encoding="utf-8")
        stripped = strip_lean_comments_and_strings(src)
        self.assertIn("set_option warningAsError true", stripped)
        self.assertIn("set_option autoImplicit false", stripped)
        self.assertIn("set_option relaxedAutoImplicit false", stripped)

        decls, open_scopes = resolve_lean_declarations(src)
        self.assertEqual(open_scopes, [])
        public_theorems = [
            str(d["full_name"])
            for d in decls
            if d["kind"] in ("theorem", "lemma") and not d["is_private"]
        ]
        self.assertEqual(tuple(public_theorems), EXPECTED_PUBLIC_THEOREMS)
        normalized_lines = {" ".join(line.split()) for line in stripped.splitlines() if line.strip()}
        for full_name in EXPECTED_PUBLIC_THEOREMS:
            expected_cmd = f"#print axioms {full_name}"
            self.assertIn(expected_cmd, normalized_lines, f"Missing {expected_cmd}")

    def test_03_trust0_kernel_replay_and_zero_sorryax(self) -> None:
        lb, lc = discover_lean_binaries()
        if not lb:
            if os.environ.get("PROOFGATE_REQUIRE_LEAN_TESTS", "").strip() == "1":
                self.fail("Expected Lean 4 binary when PROOFGATE_REQUIRE_LEAN_TESTS=1")
            self.skipTest("Lean 4 binary not installed in this environment")
        rep = verify_formal_lean_file_trust0(TARGET_LEAN, lb, lc)
        self.assertTrue(rep["passed"], rep)
        self.assertEqual(rep["lean_returncode"], 0)
        self.assertEqual(rep["forbidden_axioms"], [])
        self.assertEqual(rep["custom_axioms"], [])


if __name__ == "__main__":
    unittest.main()
