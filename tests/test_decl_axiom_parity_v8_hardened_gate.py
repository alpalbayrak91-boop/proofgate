# SPDX-License-Identifier: MIT
"""Zero-dependency unittest regression, adversarial closure, and Lean 4.36.0 replay tests for DeclAxiomParity v8.0.0 (D35..D40)."""

from __future__ import annotations

import json
import os
import pathlib
import shutil
import subprocess
import unittest

from proofgate.decl_axiom_parity_v8_hardened_gate import (
    MODULE_VERSION_DECL_AXIOM_PARITY_V8,
    ParityInputsV8,
    export_decl_axiom_parity_v8_sarif_v210,
    is_parity_clean_v8,
    live_chr36_scan,
    run_self_test,
    score_decl_axiom_parity_v8,
    verify_proof_decl_axiom_parity_v8,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
FORMAL_V8_LEAN = REPO_ROOT / "formal" / "ProofGateDeclAxiomParityV8Soundness.lean"


class TestDeclAxiomParityV8HardenedGate(unittest.TestCase):
    def test_d35_raw0_string_desync_closed_on_v8(self) -> None:
        src = 'namespace D35\ndef s : String := r"\\"\ntheorem hidden_sorry : False := sorry\n-- "\ntheorem t_ok : True := trivial\nend D35\n'
        out = "'D35.t_ok' does not depend on any axioms\n"
        r_v8 = verify_proof_decl_axiom_parity_v8(src, out, 1)
        self.assertFalse(r_v8.passed)
        self.assertEqual(r_v8.score_bps, 4)
        self.assertEqual(r_v8.actual_theorem_count, 2)
        self.assertIn("D35.hidden_sorry", r_v8.declared_theorems)
        self.assertTrue(any(f["code"] == "PG-PARITY-SRC-SORRY" for f in r_v8.findings))

    def test_d36_open_in_syntax_closed_on_v8(self) -> None:
        src = 'namespace D36\nopen Lean in syntax "my_tok_d36" : term\ntheorem t36 : True := trivial\nend D36\n'
        out = "'D36.t36' does not depend on any axioms\n"
        r_v8 = verify_proof_decl_axiom_parity_v8(src, out, 1)
        self.assertFalse(r_v8.passed)
        self.assertEqual(r_v8.score_bps, 4)
        self.assertTrue(any(f["code"] == "PG-PARITY-SRC-ELAB-MACRO" for f in r_v8.findings))

    def test_d37_bare_kernel_api_after_open_lean_closed_on_v8(self) -> None:
        src = 'import Lean\nnamespace D37\nopen Lean (addDecl)\ndef k := @addDecl\ntheorem t37 : True := trivial\nend D37\n'
        out = "'D37.t37' does not depend on any axioms\n"
        r_v8 = verify_proof_decl_axiom_parity_v8(src, out, 1)
        self.assertFalse(r_v8.passed)
        self.assertEqual(r_v8.score_bps, 4)
        self.assertTrue(any(f["code"] == "PG-PARITY-SRC-KERNEL-API" for f in r_v8.findings))

    def test_d38_guard_and_dbg_trace_closed_on_v8(self) -> None:
        src = 'namespace D38\n#guard 1 + 1 == 2\ndef f : Nat := dbg_trace "spoof"; 0\ntheorem t38 : True := trivial\nend D38\n'
        out = "'D38.t38' does not depend on any axioms\n"
        r_v8 = verify_proof_decl_axiom_parity_v8(src, out, 1)
        self.assertFalse(r_v8.passed)
        self.assertEqual(r_v8.score_bps, 4)
        codes = {f["code"] for f in r_v8.findings}
        self.assertIn("PG-PARITY-SRC-EVAL-SPOOF", codes)
        self.assertIn("PG-PARITY-SRC-DBG-TRACE", codes)

    def test_d39_multicolon_windows_and_uri_paths_closed_on_v8(self) -> None:
        src = "namespace D39\ntheorem t39 : True := trivial\nend D39\n"
        out_ok = "C:\\work\\Job.lean:4:0: info: 'D39.t39' does not depend on any axioms\n"
        out_uri = "file:///tmp/my dir/Job.lean:4:0: info: 'D39.t39' does not depend on any axioms\n"
        out_sorry = "C:\\work\\Job.lean:4:0: info: 'D39.t39' depends on axioms: [sorryAx]\n"
        self.assertEqual(verify_proof_decl_axiom_parity_v8(src, out_ok, 1).score_bps, 20000)
        self.assertEqual(verify_proof_decl_axiom_parity_v8(src, out_uri, 1).score_bps, 20000)
        r_sorry = verify_proof_decl_axiom_parity_v8(src, out_sorry, 1)
        self.assertFalse(r_sorry.passed)
        self.assertEqual(r_sorry.score_bps, 1)

    def test_d40_phantom_sorry_and_trust_ax_closed_on_v8(self) -> None:
        src = "namespace D40\ntheorem t40 : True := trivial\nend D40\n"
        out_sorry = "'D40.t40' does not depend on any axioms\n'D40.helper_def' depends on axioms: [sorryAx]\n"
        out_trust = "'D40.t40' does not depend on any axioms\n'D40.helper_def' depends on axioms: [Lean.ofReduceBool]\n"
        r_len = verify_proof_decl_axiom_parity_v8(src, out_sorry, 1, strict_phantom_receipts=False)
        r_str = verify_proof_decl_axiom_parity_v8(src, out_sorry, 1, strict_phantom_receipts=True)
        self.assertFalse(r_len.passed)
        self.assertEqual(r_len.score_bps, 1)
        self.assertFalse(r_str.passed)
        self.assertEqual(r_str.score_bps, 1)
        r_trust = verify_proof_decl_axiom_parity_v8(src, out_trust, 1, strict_phantom_receipts=False)
        self.assertFalse(r_trust.passed)
        self.assertEqual(r_trust.score_bps, 2)

    def test_v7_regressions_d29_d30_preserved(self) -> None:
        src = "namespace Reg\nprivate theorem p.{u} (a : Type u) (x : a) : x = x := rfl\nend Reg\n"
        out = "'_private.tmp.Job.0.Reg.p' does not depend on any axioms\n"
        r = verify_proof_decl_axiom_parity_v8(src, out, 1)
        self.assertTrue(r.passed)
        self.assertEqual(r.score_bps, 20000)

    def test_sarif_export_and_zero_chr36(self) -> None:
        src = 'namespace S\n#guard true\ntheorem t : True := trivial\nend S\n'
        r = verify_proof_decl_axiom_parity_v8(src, "'S.t' does not depend on any axioms\n", 1)
        sarif = export_decl_axiom_parity_v8_sarif_v210(r)
        self.assertEqual(sarif["version"], "2.1.0")
        self.assertEqual(sarif["runs"][0]["tool"]["driver"]["version"], MODULE_VERSION_DECL_AXIOM_PARITY_V8)
        self.assertEqual(live_chr36_scan([json.dumps(sarif)]), 0)

    def test_self_test_pbt_10000(self) -> None:
        res = run_self_test()
        self.assertEqual(res["status"], "PASS")
        self.assertEqual(res["pbt_trials"], 10000)
        self.assertGreaterEqual(res["min_separation_gap_bps"], 19993)
        self.assertTrue(is_parity_clean_v8(ParityInputsV8(28, 28, 28, 0, 0, 0, 0, 0, 0, 0, 0)))
        self.assertEqual(score_decl_axiom_parity_v8(ParityInputsV8(28, 28, 28, 0, 0, 0, 0, 0, 0, 0, 0)), 20000)

    def test_lean436_formal_soundness_replay_and_dogfood(self) -> None:
        lean_bin = shutil.which("lean") or str(pathlib.Path.home() / ".elan" / "bin" / "lean")
        if not pathlib.Path(lean_bin).exists():
            if os.environ.get("PROOFGATE_REQUIRE_LEAN_TESTS") == "1":
                self.fail("PROOFGATE_REQUIRE_LEAN_TESTS=1 but lean binary was not found")
            self.skipTest("lean binary not installed")
        proc = subprocess.run(
            [lean_bin, "--trust=0", "-DwarningAsError=true", str(FORMAL_V8_LEAN)],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stdout + proc.stderr)
        self.assertNotIn("sorryAx", proc.stdout)
        self.assertEqual(
            proc.stdout.count("depends on axioms") + proc.stdout.count("does not depend on any axioms"),
            28,
        )
        dogfood = verify_proof_decl_axiom_parity_v8(
            FORMAL_V8_LEAN.read_text(encoding="utf-8"),
            proc.stdout,
            28,
        )
        self.assertTrue(dogfood.passed)
        self.assertEqual(dogfood.score_bps, 20000)
        self.assertEqual(dogfood.coverage_bps, 10000)
        self.assertEqual(dogfood.matched_receipt_count, 28)


if __name__ == "__main__":
    unittest.main()
