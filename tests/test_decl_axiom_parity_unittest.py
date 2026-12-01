# SPDX-License-Identifier: MIT
"""Zero-dependency unittest suite for ProofGate Decl-Axiom Parity Gate v4.0.0 (CI-safe)."""

from __future__ import annotations

import json
import pathlib
import unittest

from proofgate.decl_axiom_parity_gate import (
    MODULE_VERSION_DECL_AXIOM_PARITY,
    ParityInputs,
    export_decl_axiom_parity_sarif_v210,
    is_parity_clean,
    live_chr36_scan,
    parse_print_axioms_output,
    run_self_test,
    score_decl_axiom_parity,
    verify_proof_decl_axiom_parity,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
LEAN_FILE = REPO_ROOT / "formal" / "ProofGateDeclAxiomParitySoundness.lean"


class TestDeclAxiomParityGateV4(unittest.TestCase):
    def test_01_self_test_and_10k_pbt(self) -> None:
        res = run_self_test()
        self.assertEqual(res["status"], "PASS")
        self.assertEqual(res["verdict"], "ACCEPT")
        self.assertEqual(res["module_version"], MODULE_VERSION_DECL_AXIOM_PARITY)
        self.assertTrue(res["d1_to_d4_closed"])
        self.assertTrue(res["d5_to_d10_closed"])
        self.assertTrue(res["d11_to_d16_closed"])
        self.assertEqual(res["pbt_trials"], 10000)
        self.assertGreaterEqual(res["min_separation_gap_bps"], 19993)
        self.assertEqual(res["chr36_count"], 0)
        self.assertEqual(res["cost_usd"], 0.0)

    def test_02_all_eight_lean_rejection_tiers(self) -> None:
        self.assertEqual(score_decl_axiom_parity(ParityInputs(0, 0, 0, 0, 0, 0, 0, 0)), 0)
        self.assertEqual(score_decl_axiom_parity(ParityInputs(2, 2, 2, 0, 1, 0, 0, 0)), 1)
        self.assertEqual(score_decl_axiom_parity(ParityInputs(2, 2, 2, 0, 0, 1, 0, 0)), 2)
        self.assertEqual(score_decl_axiom_parity(ParityInputs(2, 2, 2, 0, 0, 0, 1, 0)), 3)
        self.assertEqual(score_decl_axiom_parity(ParityInputs(2, 2, 2, 0, 0, 0, 0, 1)), 4)
        self.assertEqual(score_decl_axiom_parity(ParityInputs(3, 2, 2, 0, 0, 0, 0, 0)), 5)
        self.assertEqual(score_decl_axiom_parity(ParityInputs(2, 2, 1, 0, 0, 0, 0, 0)), 6)
        self.assertEqual(score_decl_axiom_parity(ParityInputs(2, 2, 2, 1, 0, 0, 0, 0)), 7)
        clean = ParityInputs(2, 2, 2, 0, 0, 0, 0, 0)
        self.assertTrue(is_parity_clean(clean))
        self.assertEqual(score_decl_axiom_parity(clean), 20000)

    def test_03_d1_to_d16_adversarial_closures(self) -> None:
        # D1: char-literal quote desync
        d1 = "namespace Adv\ndef q1 : Char := '\"'\naxiom evil : False\ndef q2 : Char := '\"'\ntheorem t1 : True := trivial\nend Adv\n"
        r1 = verify_proof_decl_axiom_parity(d1, "'Adv.t1' does not depend on any axioms\n", 1)
        self.assertFalse(r1.passed)
        self.assertEqual(r1.score_bps, 4)

        # D2: duplicate #print axioms receipt taint union
        d2_src = "namespace Adv\ntheorem t1 : True := trivial\nend Adv\n"
        d2_out = "'Adv.t1' depends on axioms: [sorryAx]\n'Adv.t1' depends on axioms: [propext]\n"
        self.assertIn("sorryAx", parse_print_axioms_output(d2_out)["Adv.t1"])
        r2 = verify_proof_decl_axiom_parity(d2_src, d2_out, 1)
        self.assertFalse(r2.passed)
        self.assertEqual(r2.score_bps, 1)

        # D3: anonymous section inside namespace
        d3 = "namespace Outer\nsection\ntheorem t1 : True := trivial\nend Outer\ntheorem t2 : True := trivial\n"
        r3 = verify_proof_decl_axiom_parity(
            d3,
            "'Outer.t1' does not depend on any axioms\n't2' does not depend on any axioms\n",
            2,
        )
        self.assertTrue(r3.passed)
        self.assertEqual(r3.score_bps, 20000)

        # D11: Lean 4.36.0 file:line:col warning sorry
        r11 = verify_proof_decl_axiom_parity(
            d2_src,
            "Formal.lean:12:8: warning: declaration uses 'sorry'\n'Adv.t1' does not depend on any axioms\n",
            1,
        )
        self.assertFalse(r11.passed)
        self.assertEqual(r11.score_bps, 1)

        # D12..D15: same-line axiom, attribute [implemented_by], #eval spoof, linter.all false
        for src in (
            "namespace D\ndef ok : Nat := 0 axiom evil : False\ntheorem t1 : True := trivial\nend D\n",
            "namespace D\ndef f (x : Nat) : Nat := x\nattribute [implemented_by f] f\ntheorem t1 : True := trivial\nend D\n",
            'namespace D\n#eval IO.println "\'D.t1\' does not depend on any axioms"\ntheorem t1 : True := trivial\nend D\n',
            "set_option linter.all false\nnamespace D\ntheorem t1 : True := trivial\nend D\n",
        ):
            r = verify_proof_decl_axiom_parity(src, "'D.t1' does not depend on any axioms\n", 1)
            self.assertFalse(r.passed)
            self.assertEqual(r.score_bps, 4)

        # D16: quoted #check stdout spoof rejected; valid info: file:line:col receipt accepted
        r16_bad = verify_proof_decl_axiom_parity(
            d2_src,
            "\"'Adv.t1' does not depend on any axioms\" : String\n",
            1,
        )
        self.assertFalse(r16_bad.passed)
        self.assertEqual(r16_bad.score_bps, 6)
        r16_ok = verify_proof_decl_axiom_parity(
            d2_src,
            "info: Formal.lean:2:0: 'Adv.t1' does not depend on any axioms\n",
            1,
        )
        self.assertTrue(r16_ok.passed)
        self.assertEqual(r16_ok.score_bps, 20000)

    def test_04_real_lean_soundness_file_24_theorems(self) -> None:
        self.assertTrue(LEAN_FILE.is_file())
        src = LEAN_FILE.read_text(encoding="utf-8")
        lean436_stdout = (
            "'ProofGateDeclAxiomParity.T01_zero_expected_rejects' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
            "'ProofGateDeclAxiomParity.T02_sorry_rejects_and_caps' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
            "'ProofGateDeclAxiomParity.T03_trust_rejects_and_caps' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
            "'ProofGateDeclAxiomParity.T04_custom_ax_rejects_and_caps' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
            "'ProofGateDeclAxiomParity.T05_source_escape_rejects_and_caps' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
            "'ProofGateDeclAxiomParity.T06_count_mismatch_rejects_and_caps' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
            "'ProofGateDeclAxiomParity.T07_unprinted_receipt_rejects_and_caps' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
            "'ProofGateDeclAxiomParity.T08_phantom_receipt_rejects_and_caps' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
            "'ProofGateDeclAxiomParity.T09_clean_iff_high_score' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
            "'ProofGateDeclAxiomParity.T10_noncompensatory_separation_gap' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
            "'ProofGateDeclAxiomParity.T11_receipt_taint_monotone_union' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
            "'ProofGateDeclAxiomParity.T12_duplicate_receipt_never_upgrades' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
            "'ProofGateDeclAxiomParity.T13_wae_or_unsafe_escape_caps_score' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
            "'ProofGateDeclAxiomParity.T14_hardened_v2_soundness_gap' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
            "'ProofGateDeclAxiomParity.T15_raw_interp_or_elab_escape_caps_score' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
            "'ProofGateDeclAxiomParity.T16_stdout_sorry_warning_forces_tier1' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
            "'ProofGateDeclAxiomParity.T17_hidden_multiline_decl_breaks_parity' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
            "'ProofGateDeclAxiomParity.T18_escape_addition_monotone_nonincreasing' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
            "'ProofGateDeclAxiomParity.T19_clean_witness_zero_false_positive' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
            "'ProofGateDeclAxiomParity.T20_v3_master_soundness_and_gap' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
            "'ProofGateDeclAxiomParity.T21_file_line_col_sorry_warning_tier1' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
            "'ProofGateDeclAxiomParity.T22_same_line_or_attr_eval_escape_caps_score' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
            "'ProofGateDeclAxiomParity.T23_unanchored_spoof_missing_receipt_rejects' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
            "'ProofGateDeclAxiomParity.T24_v4_master_soundness_and_gap' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
        )
        res = verify_proof_decl_axiom_parity(src, lean436_stdout, expected_theorem_count=24)
        self.assertTrue(res.passed)
        self.assertEqual(res.verdict, "ACCEPT")
        self.assertEqual(res.score_bps, 20000)
        self.assertEqual(res.actual_theorem_count, 24)
        self.assertEqual(res.matched_receipt_count, 24)
        self.assertEqual(res.phantom_receipt_count, 0)

    def test_05_sarif_v210_and_zero_chr36(self) -> None:
        src = 'namespace A\nelab "x" : tactic => pure ()\ntheorem t1 : True := trivial\nend A\n'
        res = verify_proof_decl_axiom_parity(src, "'A.t1' does not depend on any axioms\n", 1)
        sarif = export_decl_axiom_parity_sarif_v210(res)
        self.assertEqual(sarif["version"], "2.1.0")
        self.assertEqual(sarif["runs"][0]["tool"]["driver"]["version"], MODULE_VERSION_DECL_AXIOM_PARITY)
        self.assertEqual(sarif["runs"][0]["results"][0]["ruleId"], "PG-PARITY-SRC-ELAB-MACRO")
        self.assertEqual(json.dumps(sarif).encode("utf-8").count(36), 0)
        self.assertEqual(live_chr36_scan(), 0)
        self.assertEqual(LEAN_FILE.read_bytes().count(36), 0)
        self.assertEqual(pathlib.Path(__file__).read_bytes().count(36), 0)


if __name__ == "__main__":
    unittest.main()
