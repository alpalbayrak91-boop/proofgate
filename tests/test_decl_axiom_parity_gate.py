"""Pytest suite for ProofGate Declaration-Count & Axiom-Safety Parity Gate v4.0.0."""

from __future__ import annotations

import json
import pathlib

import pytest

from proofgate.cli import main as cli_main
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


def test_01_self_test_and_10k_pbt() -> None:
    res = run_self_test()
    assert res["status"] == "PASS"
    assert res["verdict"] == "ACCEPT"
    assert res["module_version"] == MODULE_VERSION_DECL_AXIOM_PARITY
    assert res["d1_to_d4_closed"] is True
    assert res["d5_to_d10_closed"] is True
    assert res["d11_to_d16_closed"] is True
    assert res["pbt_trials"] == 10000
    assert res["min_separation_gap_bps"] >= 19993
    assert res["chr36_count"] == 0
    assert res["cost_usd"] == 0.0


def test_02_all_eight_lean_rejection_tiers() -> None:
    assert score_decl_axiom_parity(ParityInputs(0, 0, 0, 0, 0, 0, 0, 0)) == 0
    assert score_decl_axiom_parity(ParityInputs(2, 2, 2, 0, 1, 0, 0, 0)) == 1
    assert score_decl_axiom_parity(ParityInputs(2, 2, 2, 0, 0, 1, 0, 0)) == 2
    assert score_decl_axiom_parity(ParityInputs(2, 2, 2, 0, 0, 0, 1, 0)) == 3
    assert score_decl_axiom_parity(ParityInputs(2, 2, 2, 0, 0, 0, 0, 1)) == 4
    assert score_decl_axiom_parity(ParityInputs(3, 2, 2, 0, 0, 0, 0, 0)) == 5
    assert score_decl_axiom_parity(ParityInputs(2, 2, 1, 0, 0, 0, 0, 0)) == 6
    assert score_decl_axiom_parity(ParityInputs(2, 2, 2, 1, 0, 0, 0, 0)) == 7
    clean = ParityInputs(2, 2, 2, 0, 0, 0, 0, 0)
    assert is_parity_clean(clean) is True
    assert score_decl_axiom_parity(clean) == 20000


def test_03_d1_char_literal_quote_desync_blocked() -> None:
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
    assert res.passed is False
    assert res.score_bps == 4
    assert any(f["code"] == "PG-PARITY-SRC-CUSTOM-AXIOM" for f in res.findings)


def test_04_d2_duplicate_receipt_taint_monotonic_union() -> None:
    src = "namespace Adv\ntheorem t1 : True := trivial\nend Adv\n"
    out = (
        "'Adv.t1' depends on axioms: [sorryAx]\n"
        "'Adv.t1' depends on axioms: [propext]\n"
    )
    parsed = parse_print_axioms_output(out)
    assert "sorryAx" in parsed["Adv.t1"]
    res = verify_proof_decl_axiom_parity(src, out, expected_theorem_count=1)
    assert res.passed is False
    assert res.score_bps == 1
    assert "Adv.t1" in res.duplicate_receipts
    assert any(f["code"] == "PG-PARITY-DUPLICATE-RECEIPT" for f in res.findings)
    assert any(f["code"].startswith("PG-PARITY-SORRY-AX:") for f in res.findings)


def test_05_d3_anonymous_section_end_unwinding() -> None:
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
    assert res.passed is True
    assert res.score_bps == 20000
    assert res.declared_theorems == ("Outer.t1", "t2")


def test_06_d4_wae_override_and_unsafe_extern_blocked() -> None:
    wae_src = "set_option warningAsError false\ntheorem t1 : True := trivial\n"
    r1 = verify_proof_decl_axiom_parity(wae_src, "'t1' does not depend on any axioms\n", 1)
    assert r1.passed is False and r1.score_bps == 4
    assert any(f["code"] == "PG-PARITY-SRC-WAE-OVERRIDE" for f in r1.findings)

    unsafe_src = "@[implemented_by fast] def slow := 0\ntheorem t1 : True := trivial\n"
    r2 = verify_proof_decl_axiom_parity(unsafe_src, "'t1' does not depend on any axioms\n", 1)
    assert r2.passed is False and r2.score_bps == 4
    assert any(f["code"] == "PG-PARITY-SRC-UNSAFE-EXTERN" for f in r2.findings)


def test_07_real_lean_soundness_file_24_theorems_multiline_stdout() -> None:
    assert LEAN_FILE.is_file()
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
    # Simulate exact Lean 4.36.0 multi-line wrapping on long names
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
    assert res.passed is True
    assert res.score_bps == 20000
    assert res.actual_theorem_count == 24
    assert res.matched_receipt_count == 24
    assert res.phantom_receipt_count == 0


def test_08_cli_self_test_and_sarif_zero_chr36(tmp_path: pathlib.Path, capsys: pytest.CaptureFixture[str]) -> None:
    sarif_path = tmp_path / "parity.sarif.json"
    rc = cli_main(["check-decl-axiom-parity", "--self-test", "--sarif-out", str(sarif_path)])
    assert rc == 0
    stdout = capsys.readouterr().out
    payload = json.loads(stdout)
    assert payload["verdict"] == "ACCEPT"
    assert payload["d1_to_d4_closed"] is True
    assert payload["d5_to_d10_closed"] is True
    assert payload["d11_to_d16_closed"] is True
    assert "\x24" not in stdout
    sarif_txt = sarif_path.read_text(encoding="utf-8")
    assert "\x24" not in sarif_txt
    sarif_doc = json.loads(sarif_txt)
    assert sarif_doc["version"] == "2.1.0"


def test_09_cli_file_and_axioms_accept_and_reject(tmp_path: pathlib.Path, capsys: pytest.CaptureFixture[str]) -> None:
    lean_p = tmp_path / "sample.lean"
    ax_ok = tmp_path / "axioms_ok.txt"
    ax_bad = tmp_path / "axioms_bad.txt"
    lean_p.write_text("namespace S\ntheorem a : True := trivial\nend S\n", encoding="utf-8")
    ax_ok.write_text("'S.a' does not depend on any axioms\n", encoding="utf-8")
    ax_bad.write_text("'S.a' depends on axioms: [sorryAx]\n", encoding="utf-8")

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
    assert rc_ok == 0
    d_ok = json.loads(capsys.readouterr().out)
    assert d_ok["verdict"] == "ACCEPT" and d_ok["score_bps"] == 20000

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
    assert rc_bad == 1
    sarif_bad = json.loads(capsys.readouterr().out)
    assert sarif_bad["runs"][0]["properties"]["verdict"] == "REJECT"
    assert sarif_bad["runs"][0]["properties"]["score_bps"] == 1
    assert len(sarif_bad["runs"][0]["results"]) >= 1


def test_10_zero_chr36_across_deliverables() -> None:
    assert live_chr36_scan() == 0
    assert LEAN_FILE.read_bytes().count(36) == 0
    assert pathlib.Path(__file__).read_bytes().count(36) == 0


def test_11_d5_raw_string_odd_quotes_blocked() -> None:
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
        assert res.passed is False and res.score_bps == 4
        assert any(f["code"] == expected_code for f in res.findings)


def test_12_d5_clean_raw_string_zero_false_positive() -> None:
    src = (
        'namespace Clean\n'
        'def banner : String := r#"theorem fake : False := sorry " end"#\n'
        'theorem t1 : True := trivial\n'
        'end Clean\n'
    )
    res = verify_proof_decl_axiom_parity(src, "'Clean.t1' does not depend on any axioms\n", 1)
    assert res.passed is True and res.score_bps == 20000


def test_13_d6_interpolated_string_code_escape_blocked() -> None:
    s1 = 'namespace A\ndef msg : String := s!"x={by sorry}"\ntheorem t1 : True := trivial\nend A\n'
    r1 = verify_proof_decl_axiom_parity(s1, "'A.t1' does not depend on any axioms\n", 1)
    assert r1.passed is False and r1.score_bps == 4
    assert any(f["code"] == "PG-PARITY-SRC-SORRY" for f in r1.findings)

    s2 = 'namespace A\ndef msg := m!"x={by native_decide}"\ntheorem t1 : True := trivial\nend A\n'
    r2 = verify_proof_decl_axiom_parity(s2, "'A.t1' does not depend on any axioms\n", 1)
    assert r2.passed is False and r2.score_bps == 4
    assert any(f["code"] == "PG-PARITY-SRC-NATIVE" for f in r2.findings)


def test_14_d6_clean_interpolated_string_zero_false_positive() -> None:
    src = (
        'namespace Clean\n'
        'def fmt (n : Nat) : String := s!"sorry_label={n + 1}"\n'
        'theorem t1 : True := trivial\n'
        'end Clean\n'
    )
    res = verify_proof_decl_axiom_parity(src, "'Clean.t1' does not depend on any axioms\n", 1)
    assert res.passed is True and res.score_bps == 20000


def test_15_d7_non_sol_axiom_unsafe_and_guillemet_options_blocked() -> None:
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
        assert res.passed is False and res.score_bps == 4, (src, res)
        assert any(f["code"] == code for f in res.findings)


def test_16_d8_multiline_and_set_option_in_theorem_extracted() -> None:
    src_hide = "namespace A\ntheorem\n  hidden_thm : True := trivial\ntheorem t1 : True := trivial\nend A\n"
    r_hide = verify_proof_decl_axiom_parity(src_hide, "'A.t1' does not depend on any axioms\n", 1)
    assert r_hide.passed is False and r_hide.score_bps == 5
    assert r_hide.actual_theorem_count == 2
    assert "A.hidden_thm" in r_hide.unprinted_theorems

    src_opt = "namespace A\nset_option autoImplicit false in theorem t2 : True := trivial\nend A\n"
    r_opt = verify_proof_decl_axiom_parity(src_opt, "'A.t2' does not depend on any axioms\n", 1)
    assert r_opt.passed is True and r_opt.score_bps == 20000


def test_17_d9_stdout_sorry_warning_and_error_rejected() -> None:
    src = "namespace A\ntheorem t1 : True := trivial\nend A\n"
    r_warn = verify_proof_decl_axiom_parity(
        src, "warning: declaration uses 'sorry'\n'A.t1' does not depend on any axioms\n", 1
    )
    assert r_warn.passed is False and r_warn.score_bps == 1
    assert any(f["code"] == "PG-PARITY-STDOUT-SORRY-WARNING" for f in r_warn.findings)

    r_err = verify_proof_decl_axiom_parity(
        src, "error: unknown identifier 'fake'\n'A.t1' does not depend on any axioms\n", 1
    )
    assert r_err.passed is False and r_err.score_bps == 4
    assert any(f["code"] == "PG-PARITY-STDOUT-ERROR" for f in r_err.findings)


def test_18_d9_unmatched_end_fails_closed() -> None:
    src = "namespace A\nend Bogus\ntheorem t1 : True := trivial\n"
    res = verify_proof_decl_axiom_parity(src, "'t1' does not depend on any axioms\n", 1)
    assert res.passed is False and res.score_bps == 4
    assert any(f["code"] == "PG-PARITY-UNMATCHED-END" for f in res.findings)


def test_19_d10_elab_macro_initialize_hooks_blocked() -> None:
    for hook in [
        'elab "cheat" : tactic => pure ()',
        'macro "cheat" : tactic => `(tactic| trivial)',
        'initialize pure ()',
        'builtin_initialize pure ()',
    ]:
        src = f"namespace A\n{hook}\ntheorem t1 : True := trivial\nend A\n"
        res = verify_proof_decl_axiom_parity(src, "'A.t1' does not depend on any axioms\n", 1)
        assert res.passed is False and res.score_bps == 4
        assert any(f["code"] == "PG-PARITY-SRC-ELAB-MACRO" for f in res.findings)


def test_20_sarif_v210_v4_metadata_and_rules() -> None:
    src = 'namespace A\nelab "x" : tactic => pure ()\ntheorem t1 : True := trivial\nend A\n'
    res = verify_proof_decl_axiom_parity(src, "'A.t1' does not depend on any axioms\n", 1)
    sarif = export_decl_axiom_parity_sarif_v210(res)
    assert sarif["runs"][0]["tool"]["driver"]["version"] == "4.0.0"
    assert sarif["runs"][0]["properties"]["verdict"] == "REJECT"
    assert sarif["runs"][0]["results"][0]["ruleId"] == "PG-PARITY-SRC-ELAB-MACRO"


def test_21_d11_lean436_file_line_col_sorry_warning_rejected() -> None:
    src = "namespace D\ntheorem t1 : True := trivial\nend D\n"
    out = "Formal.lean:12:8: warning: declaration uses 'sorry'\n'D.t1' does not depend on any axioms\n"
    res = verify_proof_decl_axiom_parity(src, out, expected_theorem_count=1)
    assert res.passed is False and res.score_bps == 1
    assert any(f["code"] == "PG-PARITY-STDOUT-SORRY-WARNING" for f in res.findings)


def test_22_d12_same_line_multi_command_axiom_unsafe_elab_theorem_blocked() -> None:
    r_ax = verify_proof_decl_axiom_parity(
        "namespace D\ndef ok : Nat := 0 axiom evil : False\ntheorem t1 : True := trivial\nend D\n",
        "'D.t1' does not depend on any axioms\n",
        1,
    )
    assert r_ax.passed is False and r_ax.score_bps == 4
    assert any(f["code"] == "PG-PARITY-SRC-CUSTOM-AXIOM" for f in r_ax.findings)

    r_un = verify_proof_decl_axiom_parity(
        "namespace D\ndef ok : Nat := 0 unsafe def h : Unit := ()\ntheorem t1 : True := trivial\nend D\n",
        "'D.t1' does not depend on any axioms\n",
        1,
    )
    assert r_un.passed is False and r_un.score_bps == 4
    assert any(f["code"] == "PG-PARITY-SRC-UNSAFE-EXTERN" for f in r_un.findings)

    r_el = verify_proof_decl_axiom_parity(
        'namespace D\ndef ok : Nat := 0 elab "x" : tactic => pure ()\ntheorem t1 : True := trivial\nend D\n',
        "'D.t1' does not depend on any axioms\n",
        1,
    )
    assert r_el.passed is False and r_el.score_bps == 4
    assert any(f["code"] == "PG-PARITY-SRC-ELAB-MACRO" for f in r_el.findings)

    r_th = verify_proof_decl_axiom_parity(
        "namespace D\ndef ok : Nat := 0 theorem hidden : True := trivial\ntheorem t1 : True := trivial\nend D\n",
        "'D.t1' does not depend on any axioms\n",
        1,
    )
    assert r_th.passed is False and r_th.score_bps == 5
    assert r_th.actual_theorem_count == 2
    assert "D.hidden" in r_th.unprinted_theorems


def test_23_d13_attribute_implemented_by_and_extern_blocked() -> None:
    for attr in [
        "attribute [implemented_by f] f",
        'attribute [extern "c_evil"] f',
        'attribute [local, extern "c_evil"] f',
    ]:
        src = f"namespace D\ndef f (x : Nat) : Nat := x\n{attr}\ntheorem t1 : True := trivial\nend D\n"
        res = verify_proof_decl_axiom_parity(src, "'D.t1' does not depend on any axioms\n", 1)
        assert res.passed is False and res.score_bps == 4
        assert any(f["code"] == "PG-PARITY-SRC-UNSAFE-EXTERN" for f in res.findings)


def test_24_d14_eval_reduce_check_run_cmd_spoof_blocked() -> None:
    for line, expected_code in [
        ('#eval IO.println "\'D.t1\' does not depend on any axioms"', "PG-PARITY-SRC-EVAL-SPOOF"),
        ("#reduce 1 + 1", "PG-PARITY-SRC-EVAL-SPOOF"),
        ('#check "\'D.t1\' does not depend on any axioms"', "PG-PARITY-SRC-EVAL-SPOOF"),
        ('run_cmd Lean.logInfo "ok"', "PG-PARITY-SRC-ELAB-MACRO"),
    ]:
        src = f"namespace D\n{line}\ntheorem t1 : True := trivial\nend D\n"
        res = verify_proof_decl_axiom_parity(src, "'D.t1' does not depend on any axioms\n", 1)
        assert res.passed is False and res.score_bps == 4
        assert any(f["code"] == expected_code for f in res.findings)


def test_25_d15_linter_all_and_sorry_as_error_override_blocked() -> None:
    for opt in [
        "set_option linter.all false",
        "set_option sorryAsError false",
        "set_option warningAsError 0",
    ]:
        src = f"{opt}\nnamespace D\ntheorem t1 : True := trivial\nend D\n"
        res = verify_proof_decl_axiom_parity(src, "'D.t1' does not depend on any axioms\n", 1)
        assert res.passed is False and res.score_bps == 4
        assert any(f["code"] == "PG-PARITY-SRC-WAE-OVERRIDE" for f in res.findings)


def test_26_d16_quoted_check_stdout_spoof_rejected() -> None:
    src = "namespace D\ntheorem t1 : True := trivial\nend D\n"
    spoof_out = "\"'D.t1' does not depend on any axioms\" : String\n"
    res = verify_proof_decl_axiom_parity(src, spoof_out, expected_theorem_count=1)
    assert res.passed is False and res.score_bps == 6
    assert "D.t1" in res.unprinted_theorems


def test_27_d16_info_prefixed_valid_receipt_zero_false_positive() -> None:
    src = "namespace D\ntheorem t1 : True := trivial\nend D\n"
    out = "info: Formal.lean:2:0: 'D.t1' does not depend on any axioms\n"
    res = verify_proof_decl_axiom_parity(src, out, expected_theorem_count=1)
    assert res.passed is True and res.score_bps == 20000
