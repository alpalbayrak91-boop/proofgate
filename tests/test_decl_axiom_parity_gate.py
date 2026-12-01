# SPDX-License-Identifier: MIT
"""Unittest & pytest suite for ProofGate Declaration-Count & Axiom-Safety Parity Gate v4.0.0 CLI."""

from __future__ import annotations

import contextlib
import io
import json
import pathlib
import subprocess
import sys
import tempfile
import unittest

from proofgate.cli import main as cli_main
from proofgate.cli import run_cli_self_test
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


class TestDeclAxiomParityGate(unittest.TestCase):
    def test_01_self_test_and_10k_pbt(self) -> None:
        res = run_self_test()
        self.assertEqual(res["status"], "PASS")
        self.assertEqual(res["verdict"], "ACCEPT")
        self.assertEqual(res["module_version"], MODULE_VERSION_DECL_AXIOM_PARITY)
        self.assertIs(res["d1_to_d4_closed"], True)
        self.assertIs(res["d5_to_d10_closed"], True)
        self.assertIs(res["d11_to_d16_closed"], True)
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
        self.assertIs(is_parity_clean(clean), True)
        self.assertEqual(score_decl_axiom_parity(clean), 20000)

    def test_03_d1_char_literal_quote_desync_blocked(self) -> None:
        src = (
            "namespace Adv\n"
            "def q1 : Char := '\"'\n"
            "axiom hidden_evil : False\n"
            "def q2 : Char := '\"'\n"
            "theorem t1 : True := trivial\n"
            "end Adv\n"
        )
        out = "'Adv.t1' does not depend on any axioms\n"
        res = verify_proof_decl_axiom_parity(src, out, expected_theorem_count=1)
        self.assertIs(res.passed, False)
        self.assertEqual(res.score_bps, 4)
        self.assertTrue(any(f["code"] == "PG-PARITY-SRC-CUSTOM-AXIOM" for f in res.findings))

    def test_04_d2_duplicate_receipt_taint_monotonic_union(self) -> None:
        src = "namespace Adv\ntheorem t1 : True := trivial\nend Adv\n"
        out = (
            "'Adv.t1' depends on axioms: [sorryAx]\n"
            "'Adv.t1' depends on axioms: [propext]\n"
        )
        parsed = parse_print_axioms_output(out)
        self.assertIn("sorryAx", parsed["Adv.t1"])
        res = verify_proof_decl_axiom_parity(src, out, expected_theorem_count=1)
        self.assertIs(res.passed, False)
        self.assertEqual(res.score_bps, 1)
        self.assertIn("Adv.t1", res.duplicate_receipts)
        self.assertTrue(any(f["code"] == "PG-PARITY-DUPLICATE-RECEIPT" for f in res.findings))
        self.assertTrue(any(f["code"].startswith("PG-PARITY-SORRY-AX:") for f in res.findings))

    def test_05_d3_anonymous_section_end_unwinding(self) -> None:
        src = (
            "namespace Outer\n"
            "section\n"
            "theorem t1 : True := trivial\n"
            "end Outer\n"
            "theorem t2 : True := trivial\n"
        )
        out = (
            "'Outer.t1' does not depend on any axioms\n"
            "'t2' does not depend on any axioms\n"
        )
        res = verify_proof_decl_axiom_parity(src, out, expected_theorem_count=2)
        self.assertIs(res.passed, True)
        self.assertEqual(res.score_bps, 20000)
        self.assertEqual(res.declared_theorems, ("Outer.t1", "t2"))

    def test_06_d4_wae_override_and_unsafe_extern_blocked(self) -> None:
        wae_src = "set_option warningAsError false\ntheorem t1 : True := trivial\n"
        r1 = verify_proof_decl_axiom_parity(wae_src, "'t1' does not depend on any axioms\n", 1)
        self.assertIs(r1.passed, False)
        self.assertEqual(r1.score_bps, 4)
        self.assertTrue(any(f["code"] == "PG-PARITY-SRC-WAE-OVERRIDE" for f in r1.findings))

        unsafe_src = "@[implemented_by fast] def slow := 0\ntheorem t1 : True := trivial\n"
        r2 = verify_proof_decl_axiom_parity(unsafe_src, "'t1' does not depend on any axioms\n", 1)
        self.assertIs(r2.passed, False)
        self.assertEqual(r2.score_bps, 4)
        self.assertTrue(any(f["code"] == "PG-PARITY-SRC-UNSAFE-EXTERN" for f in r2.findings))

    def test_07_real_lean_soundness_file_24_theorems_multiline_stdout(self) -> None:
        self.assertTrue(LEAN_FILE.is_file())
        src = LEAN_FILE.read_text(encoding="utf-8")
        names = [
            "T01_zero_expected_rejects",
            "T02_sorry_rejects_and_caps",
            "T03_trust_rejects_and_caps",
            "T04_custom_ax_rejects_and_caps",
            "T05_source_escape_rejects_and_caps",
            "T06_count_mismatch_rejects_and_caps",
            "T07_unprinted_receipt_rejects_and_caps",
            "T08_phantom_receipt_rejects_and_caps",
            "T09_clean_iff_high_score",
            "T10_noncompensatory_separation_gap",
            "T11_receipt_taint_monotone_union",
            "T12_duplicate_receipt_never_upgrades",
            "T13_wae_or_unsafe_escape_caps_score",
            "T14_hardened_v2_soundness_gap",
            "T15_raw_interp_or_elab_escape_caps_score",
            "T16_stdout_sorry_warning_forces_tier1",
            "T17_hidden_multiline_decl_breaks_parity",
            "T18_escape_addition_monotone_nonincreasing",
            "T19_clean_witness_zero_false_positive",
            "T20_v3_master_soundness_and_gap",
            "T21_file_line_col_sorry_warning_tier1",
            "T22_same_line_or_attr_eval_escape_caps_score",
            "T23_unanchored_spoof_missing_receipt_rejects",
            "T24_v4_master_soundness_and_gap",
        ]
        out_lines = []
        for idx, n in enumerate(names):
            if idx % 2 == 0:
                out_lines.append(
                    f"'ProofGateDeclAxiomParity.{n}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                )
            else:
                out_lines.append(
                    f"'ProofGateDeclAxiomParity.{n}' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]"
                )
        out = "\n".join(out_lines) + "\n"
        res = verify_proof_decl_axiom_parity(src, out, expected_theorem_count=24)
        self.assertIs(res.passed, True)
        self.assertEqual(res.score_bps, 20000)
        self.assertEqual(res.actual_theorem_count, 24)
        self.assertEqual(res.matched_receipt_count, 24)
        self.assertEqual(res.phantom_receipt_count, 0)

    def test_08_cli_self_test_and_sarif_zero_chr36(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            sarif_path = pathlib.Path(td) / "parity.sarif.json"
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = cli_main(["check-decl-axiom-parity", "--self-test", "--sarif-out", str(sarif_path)])
            self.assertEqual(rc, 0)
            stdout = buf.getvalue()
            payload = json.loads(stdout)
            self.assertEqual(payload["verdict"], "ACCEPT")
            self.assertIs(payload["d1_to_d4_closed"], True)
            self.assertIs(payload["d5_to_d10_closed"], True)
            self.assertIs(payload["d11_to_d16_closed"], True)
            self.assertNotIn(chr(36), stdout)
            sarif_txt = sarif_path.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), sarif_txt)
            sarif_doc = json.loads(sarif_txt)
            self.assertEqual(sarif_doc["version"], "2.1.0")

    def test_09_cli_file_and_axioms_accept_and_reject(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp_path = pathlib.Path(td)
            lean_p = tmp_path / "sample.lean"
            ax_ok = tmp_path / "axioms_ok.txt"
            ax_bad = tmp_path / "axioms_bad.txt"
            lean_p.write_text("namespace S\ntheorem a : True := trivial\nend S\n", encoding="utf-8")
            ax_ok.write_text("'S.a' does not depend on any axioms\n", encoding="utf-8")
            ax_bad.write_text("'S.a' depends on axioms: [sorryAx]\n", encoding="utf-8")

            buf_ok = io.StringIO()
            with contextlib.redirect_stdout(buf_ok):
                rc_ok = cli_main([
                    "check-decl-axiom-parity",
                    str(lean_p),
                    "--axioms-file",
                    str(ax_ok),
                    "--expected",
                    "1",
                    "--format",
                    "json",
                ])
            self.assertEqual(rc_ok, 0)
            d_ok = json.loads(buf_ok.getvalue())
            self.assertEqual(d_ok["verdict"], "ACCEPT")
            self.assertEqual(d_ok["score_bps"], 20000)

            buf_bad = io.StringIO()
            with contextlib.redirect_stdout(buf_bad):
                rc_bad = cli_main([
                    "check-decl-axiom-parity",
                    str(lean_p),
                    "--axioms-file",
                    str(ax_bad),
                    "--expected",
                    "1",
                    "--format",
                    "sarif",
                ])
            self.assertEqual(rc_bad, 1)
            sarif_bad = json.loads(buf_bad.getvalue())
            self.assertEqual(sarif_bad["runs"][0]["properties"]["verdict"], "REJECT")
            self.assertEqual(sarif_bad["runs"][0]["properties"]["score_bps"], 1)
            self.assertGreaterEqual(len(sarif_bad["runs"][0]["results"]), 1)

    def test_10_zero_chr36_across_deliverables(self) -> None:
        self.assertEqual(live_chr36_scan(), 0)
        self.assertEqual(LEAN_FILE.read_bytes().count(36), 0)
        self.assertEqual(pathlib.Path(__file__).read_bytes().count(36), 0)
        self.assertEqual((REPO_ROOT / "proofgate" / "cli.py").read_bytes().count(36), 0)

    def test_11_d5_raw_string_odd_quotes_blocked(self) -> None:
        for src, expected_code in [
            (
                'namespace A\ndef r1 := r#" a " b "#\naxiom evil_raw : False\ndef r2 := r#" c " d "#\ntheorem t1 : True := trivial\nend A\n',
                "PG-PARITY-SRC-CUSTOM-AXIOM",
            ),
            (
                'namespace A\ndef r1 := r##" x " y "##\ndef p : False := sorry\ndef r2 := r##" z " w "##\ntheorem t1 : True := trivial\nend A\n',
                "PG-PARITY-SRC-SORRY",
            ),
        ]:
            res = verify_proof_decl_axiom_parity(src, "'A.t1' does not depend on any axioms\n", 1)
            self.assertIs(res.passed, False)
            self.assertEqual(res.score_bps, 4)
            self.assertTrue(any(f["code"] == expected_code for f in res.findings))

    def test_12_d5_clean_raw_string_zero_false_positive(self) -> None:
        src = (
            'namespace Clean\n'
            'def banner : String := r#"theorem fake : False := sorry " end"#\n'
            'theorem t1 : True := trivial\n'
            'end Clean\n'
        )
        res = verify_proof_decl_axiom_parity(src, "'Clean.t1' does not depend on any axioms\n", 1)
        self.assertIs(res.passed, True)
        self.assertEqual(res.score_bps, 20000)

    def test_13_d6_interpolated_string_code_escape_blocked(self) -> None:
        s1 = 'namespace A\ndef msg : String := s!"x={by sorry}"\ntheorem t1 : True := trivial\nend A\n'
        r1 = verify_proof_decl_axiom_parity(s1, "'A.t1' does not depend on any axioms\n", 1)
        self.assertIs(r1.passed, False)
        self.assertEqual(r1.score_bps, 4)
        self.assertTrue(any(f["code"] == "PG-PARITY-SRC-SORRY" for f in r1.findings))

        s2 = 'namespace A\ndef msg := m!"x={by native_decide}"\ntheorem t1 : True := trivial\nend A\n'
        r2 = verify_proof_decl_axiom_parity(s2, "'A.t1' does not depend on any axioms\n", 1)
        self.assertIs(r2.passed, False)
        self.assertEqual(r2.score_bps, 4)
        self.assertTrue(any(f["code"] == "PG-PARITY-SRC-NATIVE" for f in r2.findings))

    def test_14_d6_clean_interpolated_string_zero_false_positive(self) -> None:
        src = (
            'namespace Clean\n'
            'def fmt (n : Nat) : String := s!"sorry_label={n + 1}"\n'
            'theorem t1 : True := trivial\n'
            'end Clean\n'
        )
        res = verify_proof_decl_axiom_parity(src, "'Clean.t1' does not depend on any axioms\n", 1)
        self.assertIs(res.passed, True)
        self.assertEqual(res.score_bps, 20000)

    def test_15_d7_non_sol_axiom_unsafe_and_guillemet_options_blocked(self) -> None:
        attacks = [
            ("namespace A\nopen Nat in axiom evil_in : False\ntheorem t1 : True := trivial\nend A\n", "PG-PARITY-SRC-CUSTOM-AXIOM"),
            ("namespace A\n@[inline] axiom evil_attr : False\ntheorem t1 : True := trivial\nend A\n", "PG-PARITY-SRC-CUSTOM-AXIOM"),
            ("namespace A\nnoncomputable axiom evil_nc : False\ntheorem t1 : True := trivial\nend A\n", "PG-PARITY-SRC-CUSTOM-AXIOM"),
            ("namespace A\nopen Nat in unsafe def evil_u : Nat := 0\ntheorem t1 : True := trivial\nend A\n", "PG-PARITY-SRC-UNSAFE-EXTERN"),
            ("set_option \u00abwarningAsError\u00bb false\nnamespace A\ntheorem t1 : True := trivial\nend A\n", "PG-PARITY-SRC-WAE-OVERRIDE"),
            ("set_option debug.\u00abskipKernelTC\u00bb true\nnamespace A\ntheorem t1 : True := trivial\nend A\n", "PG-PARITY-SRC-SKIP-TC"),
        ]
        for src, code in attacks:
            res = verify_proof_decl_axiom_parity(src, "'A.t1' does not depend on any axioms\n", 1)
            self.assertIs(res.passed, False, msg=f"{src}: {res}")
            self.assertEqual(res.score_bps, 4)
            self.assertTrue(any(f["code"] == code for f in res.findings))

    def test_16_d8_multiline_and_set_option_in_theorem_extracted(self) -> None:
        src_hide = "namespace A\ntheorem\n  hidden_thm : True := trivial\ntheorem t1 : True := trivial\nend A\n"
        r_hide = verify_proof_decl_axiom_parity(src_hide, "'A.t1' does not depend on any axioms\n", 1)
        self.assertIs(r_hide.passed, False)
        self.assertEqual(r_hide.score_bps, 5)
        self.assertEqual(r_hide.actual_theorem_count, 2)
        self.assertIn("A.hidden_thm", r_hide.unprinted_theorems)

        src_opt = "namespace A\nset_option autoImplicit false in theorem t2 : True := trivial\nend A\n"
        r_opt = verify_proof_decl_axiom_parity(src_opt, "'A.t2' does not depend on any axioms\n", 1)
        self.assertIs(r_opt.passed, True)
        self.assertEqual(r_opt.score_bps, 20000)

    def test_17_d9_stdout_sorry_warning_and_error_rejected(self) -> None:
        src = "namespace A\ntheorem t1 : True := trivial\nend A\n"
        r_warn = verify_proof_decl_axiom_parity(
            src, "warning: declaration uses 'sorry'\n'A.t1' does not depend on any axioms\n", 1
        )
        self.assertIs(r_warn.passed, False)
        self.assertEqual(r_warn.score_bps, 1)
        self.assertTrue(any(f["code"] == "PG-PARITY-STDOUT-SORRY-WARNING" for f in r_warn.findings))

        r_err = verify_proof_decl_axiom_parity(
            src, "error: unknown identifier 'fake'\n'A.t1' does not depend on any axioms\n", 1
        )
        self.assertIs(r_err.passed, False)
        self.assertEqual(r_err.score_bps, 4)
        self.assertTrue(any(f["code"] == "PG-PARITY-STDOUT-ERROR" for f in r_err.findings))

    def test_18_d9_unmatched_end_fails_closed(self) -> None:
        src = "namespace A\nend Bogus\ntheorem t1 : True := trivial\n"
        res = verify_proof_decl_axiom_parity(src, "'t1' does not depend on any axioms\n", 1)
        self.assertIs(res.passed, False)
        self.assertEqual(res.score_bps, 4)
        self.assertTrue(any(f["code"] == "PG-PARITY-UNMATCHED-END" for f in res.findings))

    def test_19_d10_elab_macro_initialize_hooks_blocked(self) -> None:
        for hook in [
            'elab "cheat" : tactic => pure ()',
            'macro "cheat" : tactic => `(tactic| trivial)',
            'initialize pure ()',
            'builtin_initialize pure ()',
        ]:
            src = f"namespace A\n{hook}\ntheorem t1 : True := trivial\nend A\n"
            res = verify_proof_decl_axiom_parity(src, "'A.t1' does not depend on any axioms\n", 1)
            self.assertIs(res.passed, False)
            self.assertEqual(res.score_bps, 4)
            self.assertTrue(any(f["code"] == "PG-PARITY-SRC-ELAB-MACRO" for f in res.findings))

    def test_20_sarif_v210_v4_metadata_and_rules(self) -> None:
        src = 'namespace A\nelab "x" : tactic => pure ()\ntheorem t1 : True := trivial\nend A\n'
        res = verify_proof_decl_axiom_parity(src, "'A.t1' does not depend on any axioms\n", 1)
        sarif = export_decl_axiom_parity_sarif_v210(res)
        self.assertEqual(sarif["runs"][0]["tool"]["driver"]["version"], "4.0.0")
        self.assertEqual(sarif["runs"][0]["properties"]["verdict"], "REJECT")
        self.assertEqual(sarif["runs"][0]["results"][0]["ruleId"], "PG-PARITY-SRC-ELAB-MACRO")

    def test_21_d11_lean436_file_line_col_sorry_warning_rejected(self) -> None:
        src = "namespace D\ntheorem t1 : True := trivial\nend D\n"
        out = "Formal.lean:12:8: warning: declaration uses 'sorry'\n'D.t1' does not depend on any axioms\n"
        res = verify_proof_decl_axiom_parity(src, out, expected_theorem_count=1)
        self.assertIs(res.passed, False)
        self.assertEqual(res.score_bps, 1)
        self.assertTrue(any(f["code"] == "PG-PARITY-STDOUT-SORRY-WARNING" for f in res.findings))

    def test_22_d12_same_line_multi_command_axiom_unsafe_elab_theorem_blocked(self) -> None:
        r_ax = verify_proof_decl_axiom_parity(
            "namespace D\ndef ok : Nat := 0 axiom evil : False\ntheorem t1 : True := trivial\nend D\n",
            "'D.t1' does not depend on any axioms\n",
            1,
        )
        self.assertIs(r_ax.passed, False)
        self.assertEqual(r_ax.score_bps, 4)
        self.assertTrue(any(f["code"] == "PG-PARITY-SRC-CUSTOM-AXIOM" for f in r_ax.findings))

        r_un = verify_proof_decl_axiom_parity(
            "namespace D\ndef ok : Nat := 0 unsafe def h : Unit := ()\ntheorem t1 : True := trivial\nend D\n",
            "'D.t1' does not depend on any axioms\n",
            1,
        )
        self.assertIs(r_un.passed, False)
        self.assertEqual(r_un.score_bps, 4)
        self.assertTrue(any(f["code"] == "PG-PARITY-SRC-UNSAFE-EXTERN" for f in r_un.findings))

        r_el = verify_proof_decl_axiom_parity(
            'namespace D\ndef ok : Nat := 0 elab "x" : tactic => pure ()\ntheorem t1 : True := trivial\nend D\n',
            "'D.t1' does not depend on any axioms\n",
            1,
        )
        self.assertIs(r_el.passed, False)
        self.assertEqual(r_el.score_bps, 4)
        self.assertTrue(any(f["code"] == "PG-PARITY-SRC-ELAB-MACRO" for f in r_el.findings))

        r_th = verify_proof_decl_axiom_parity(
            "namespace D\ndef ok : Nat := 0 theorem hidden : True := trivial\ntheorem t1 : True := trivial\nend D\n",
            "'D.t1' does not depend on any axioms\n",
            1,
        )
        self.assertIs(r_th.passed, False)
        self.assertEqual(r_th.score_bps, 5)
        self.assertEqual(r_th.actual_theorem_count, 2)
        self.assertIn("D.hidden", r_th.unprinted_theorems)

    def test_23_d13_attribute_implemented_by_and_extern_blocked(self) -> None:
        for attr in [
            "attribute [implemented_by f] f",
            'attribute [extern "c_evil"] f',
            'attribute [local, extern "c_evil"] f',
        ]:
            src = f"namespace D\ndef f (x : Nat) : Nat := x\n{attr}\ntheorem t1 : True := trivial\nend D\n"
            res = verify_proof_decl_axiom_parity(src, "'D.t1' does not depend on any axioms\n", 1)
            self.assertIs(res.passed, False)
            self.assertEqual(res.score_bps, 4)
            self.assertTrue(any(f["code"] == "PG-PARITY-SRC-UNSAFE-EXTERN" for f in res.findings))

    def test_24_d14_eval_reduce_check_run_cmd_spoof_blocked(self) -> None:
        for line, expected_code in [
            ('#eval IO.println "\'D.t1\' does not depend on any axioms"', "PG-PARITY-SRC-EVAL-SPOOF"),
            ("#reduce 1 + 1", "PG-PARITY-SRC-EVAL-SPOOF"),
            ('#check "\'D.t1\' does not depend on any axioms"', "PG-PARITY-SRC-EVAL-SPOOF"),
            ('run_cmd Lean.logInfo "ok"', "PG-PARITY-SRC-ELAB-MACRO"),
        ]:
            src = f"namespace D\n{line}\ntheorem t1 : True := trivial\nend D\n"
            res = verify_proof_decl_axiom_parity(src, "'D.t1' does not depend on any axioms\n", 1)
            self.assertIs(res.passed, False)
            self.assertEqual(res.score_bps, 4)
            self.assertTrue(any(f["code"] == expected_code for f in res.findings))

    def test_25_d15_linter_all_and_sorry_as_error_override_blocked(self) -> None:
        for opt in [
            "set_option linter.all false",
            "set_option sorryAsError false",
            "set_option warningAsError 0",
        ]:
            src = f"{opt}\nnamespace D\ntheorem t1 : True := trivial\nend D\n"
            res = verify_proof_decl_axiom_parity(src, "'D.t1' does not depend on any axioms\n", 1)
            self.assertIs(res.passed, False)
            self.assertEqual(res.score_bps, 4)
            self.assertTrue(any(f["code"] == "PG-PARITY-SRC-WAE-OVERRIDE" for f in res.findings))

    def test_26_d16_quoted_check_stdout_spoof_rejected(self) -> None:
        src = "namespace D\ntheorem t1 : True := trivial\nend D\n"
        spoof_out = "\"'D.t1' does not depend on any axioms\" : String\n"
        res = verify_proof_decl_axiom_parity(src, spoof_out, expected_theorem_count=1)
        self.assertIs(res.passed, False)
        self.assertEqual(res.score_bps, 6)
        self.assertIn("D.t1", res.unprinted_theorems)

    def test_27_d16_info_prefixed_valid_receipt_zero_false_positive(self) -> None:
        src = "namespace D\ntheorem t1 : True := trivial\nend D\n"
        out = "info: Formal.lean:2:0: 'D.t1' does not depend on any axioms\n"
        res = verify_proof_decl_axiom_parity(src, out, expected_theorem_count=1)
        self.assertIs(res.passed, True)
        self.assertEqual(res.score_bps, 20000)

    def test_28_cli_alias_and_junit_format(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp_path = pathlib.Path(td)
            lean_p = tmp_path / "alias_sample.lean"
            ax_p = tmp_path / "axioms.txt"
            lean_p.write_text("namespace A\ntheorem t1 : True := trivial\nend A\n", encoding="utf-8")
            ax_p.write_text("'A.t1' does not depend on any axioms\n", encoding="utf-8")

            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = cli_main([
                    "decl-axiom-parity",
                    str(lean_p),
                    "--axioms-stdout",
                    str(ax_p),
                    "--expected-count",
                    "1",
                    "--format",
                    "junit",
                ])
            self.assertEqual(rc, 0)
            xml_out = buf.getvalue()
            self.assertIn("ProofGate.DeclAxiomParityGate", xml_out)
            self.assertNotIn(chr(36), xml_out)

    def test_29_cli_missing_input_and_unreadable_file_fail_closed(self) -> None:
        buf_missing = io.StringIO()
        with contextlib.redirect_stdout(buf_missing):
            rc_missing = cli_main(["check-decl-axiom-parity"])
        self.assertEqual(rc_missing, 1)
        err_missing = json.loads(buf_missing.getvalue())
        self.assertEqual(err_missing["verdict"], "REJECT")
        self.assertEqual(err_missing["primary_code"], "REJECT_PARITY_V4_MISSING_INPUT")

        with tempfile.TemporaryDirectory() as td:
            missing_lean = pathlib.Path(td) / "nonexistent.lean"
            buf_bad = io.StringIO()
            with contextlib.redirect_stdout(buf_bad):
                rc_bad = cli_main(["check-decl-axiom-parity", str(missing_lean), "--expected", "1"])
            self.assertEqual(rc_bad, 1)
            err_bad = json.loads(buf_bad.getvalue())
            self.assertEqual(err_bad["verdict"], "REJECT")
            self.assertEqual(err_bad["primary_code"], "REJECT_PARITY_V4_LEAN_READ_ERROR")

    def test_30_cli_subprocess_w_error_invocation(self) -> None:
        proc = subprocess.run(
            [
                sys.executable,
                "-W",
                "error",
                "-m",
                "proofgate.cli",
                "check-decl-axiom-parity",
                "--self-test",
            ],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stderr)
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["verdict"], "ACCEPT")
        self.assertEqual(payload["pbt_trials"], 10000)
        self.assertNotIn(chr(36), proc.stdout)

    def test_31_cli_top_level_self_test_includes_parity_v4(self) -> None:
        st = run_cli_self_test()
        self.assertTrue(st["all_pass"])
        self.assertTrue(st["checks"]["decl_axiom_parity_v4"])
        self.assertTrue(st["checks"]["decl_axiom_parity_v8"])


if __name__ == "__main__":
    unittest.main()
