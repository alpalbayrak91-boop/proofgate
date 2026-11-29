"""Tests for `proofgate check-decl-axiom-parity-v5` CLI subcommand (FLEX-202611282239-B65A12)."""
from __future__ import annotations

import json
import pathlib
import pytest

from proofgate.cli import main

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
CLI_SOUNDNESS_LEAN = REPO_ROOT / "formal" / "ProofGateCliCheckDeclAxiomParityV5Soundness.lean"

CLEAN_AXIOMS_10 = "\n".join([
    "'ProofGate.CliCheckDeclAxiomParityV5.cli_exit_zero_iff_accept' depends on axioms: [propext]",
    "'ProofGate.CliCheckDeclAxiomParityV5.cli_chr36_fail_closed' depends on axioms: [propext]",
    "'ProofGate.CliCheckDeclAxiomParityV5.cli_adversarial_demo_always_rejects' depends on axioms: [propext]",
    "'ProofGate.CliCheckDeclAxiomParityV5.cli_io_error_fail_closed' depends on axioms: [propext]",
    "'ProofGate.CliCheckDeclAxiomParityV5.cli_missing_axioms_stdout_fail_closed' depends on axioms: [propext]",
    "'ProofGate.CliCheckDeclAxiomParityV5.cli_zero_expected_count_fail_closed' depends on axioms: [propext]",
    "'ProofGate.CliCheckDeclAxiomParityV5.cli_parity_score_separation' depends on axioms: [propext, Classical.choice, Quot.sound]",
    "'ProofGate.CliCheckDeclAxiomParityV5.cli_strict_classical_monotonicity' depends on axioms: [propext]",
    "'ProofGate.CliCheckDeclAxiomParityV5.cli_no_classical_rejects_classical_axiom' depends on axioms: [propext]",
    "'ProofGate.CliCheckDeclAxiomParityV5.cli_sarif_zero_errors_iff_exit_zero' depends on axioms: [propext]",
]) + "\n"


def test_self_test_json_and_sarif_out(tmp_path: pathlib.Path, capsys: pytest.CaptureFixture[str]) -> None:
    sarif_file = tmp_path / "parity_v5_selftest.sarif"
    rc = main(["check-decl-axiom-parity-v5", "--self-test", "--sarif-out", str(sarif_file)])
    out = capsys.readouterr().out
    assert rc == 0
    assert chr(36) not in out
    payload = json.loads(out)
    assert payload["verdict"] == "ACCEPT"
    assert payload["passed"] is True
    assert payload["score_bps"] == 20000
    assert sarif_file.exists()
    sarif_text = sarif_file.read_text(encoding="utf-8")
    assert chr(36) not in sarif_text
    sarif_obj = json.loads(sarif_text)
    assert sarif_obj["version"] == "2.1.0"
    assert sarif_obj["runs"][0]["results"] == []


def test_alias_decl_axiom_parity_v5_self_test(capsys: pytest.CaptureFixture[str]) -> None:
    rc = main(["decl-axiom-parity-v5", "--self-test", "--format", "sarif"])
    out = capsys.readouterr().out
    assert rc == 0
    assert chr(36) not in out
    sarif_obj = json.loads(out)
    assert sarif_obj["version"] == "2.1.0"
    assert sarif_obj["runs"][0]["properties"]["verdict"] == "ACCEPT"


def test_self_test_junit_format(capsys: pytest.CaptureFixture[str]) -> None:
    rc = main(["check-decl-axiom-parity-v5", "--self-test", "--format", "junit"])
    out = capsys.readouterr().out
    assert rc == 0
    assert chr(36) not in out
    assert "ProofGate.DeclAxiomParityV5" in out


def test_adversarial_demo_rejects_d17_d22(capsys: pytest.CaptureFixture[str]) -> None:
    rc = main(["check-decl-axiom-parity-v5", "--adversarial-demo"])
    out = capsys.readouterr().out
    assert rc == 1
    assert chr(36) not in out
    payload = json.loads(out)
    assert payload["verdict"] == "REJECT"
    assert payload["passed"] is False
    assert payload["score_bps"] <= 7
    assert len(payload["findings"]) >= 1


def test_file_mode_accepts_own_lean436_soundness_file(tmp_path: pathlib.Path, capsys: pytest.CaptureFixture[str]) -> None:
    ax_file = tmp_path / "axioms.out"
    ax_file.write_text(CLEAN_AXIOMS_10, encoding="utf-8")
    rc = main([
        "check-decl-axiom-parity-v5",
        str(CLI_SOUNDNESS_LEAN),
        "--axioms-stdout",
        str(ax_file),
        "--expected-count",
        "10",
    ])
    out = capsys.readouterr().out
    assert rc == 0
    assert chr(36) not in out
    payload = json.loads(out)
    assert payload["verdict"] == "ACCEPT"
    assert payload["actual_theorem_count"] == 10
    assert payload["matched_receipt_count"] == 10
    assert payload["phantom_receipt_count"] == 0
    assert payload["score_bps"] == 20000


def test_file_mode_no_classical_rejects_classical_choice(tmp_path: pathlib.Path, capsys: pytest.CaptureFixture[str]) -> None:
    ax_file = tmp_path / "axioms.out"
    ax_file.write_text(CLEAN_AXIOMS_10, encoding="utf-8")
    rc = main([
        "check-decl-axiom-parity-v5",
        str(CLI_SOUNDNESS_LEAN),
        "--axioms-stdout",
        str(ax_file),
        "--expected-count",
        "10",
        "--no-classical",
    ])
    out = capsys.readouterr().out
    assert rc == 1
    payload = json.loads(out)
    assert payload["verdict"] == "REJECT"
    assert payload["passed"] is False


def test_file_mode_wrong_expected_count_rejects(tmp_path: pathlib.Path, capsys: pytest.CaptureFixture[str]) -> None:
    ax_file = tmp_path / "axioms.out"
    ax_file.write_text(CLEAN_AXIOMS_10, encoding="utf-8")
    rc = main([
        "check-decl-axiom-parity-v5",
        str(CLI_SOUNDNESS_LEAN),
        "--axioms-stdout",
        str(ax_file),
        "--expected-count",
        "11",
    ])
    out = capsys.readouterr().out
    assert rc == 1
    payload = json.loads(out)
    assert payload["verdict"] == "REJECT"


def test_file_mode_missing_axioms_stdout_fail_closed(capsys: pytest.CaptureFixture[str]) -> None:
    rc = main(["check-decl-axiom-parity-v5", str(CLI_SOUNDNESS_LEAN), "--expected-count", "10"])
    out = capsys.readouterr().out
    assert rc == 1
    payload = json.loads(out)
    assert payload["primary_code"] == "REJECT_MISSING_AXIOMS_STDOUT"


def test_file_mode_nonpositive_expected_count_fail_closed(tmp_path: pathlib.Path, capsys: pytest.CaptureFixture[str]) -> None:
    ax_file = tmp_path / "axioms.out"
    ax_file.write_text(CLEAN_AXIOMS_10, encoding="utf-8")
    rc = main([
        "check-decl-axiom-parity-v5",
        str(CLI_SOUNDNESS_LEAN),
        "--axioms-stdout",
        str(ax_file),
        "--expected-count",
        "0",
    ])
    out = capsys.readouterr().out
    assert rc == 1
    payload = json.loads(out)
    assert payload["primary_code"] == "REJECT_INVALID_EXPECTED_COUNT"


def test_file_mode_missing_lean_file_read_error(tmp_path: pathlib.Path, capsys: pytest.CaptureFixture[str]) -> None:
    ax_file = tmp_path / "axioms.out"
    ax_file.write_text(CLEAN_AXIOMS_10, encoding="utf-8")
    rc = main([
        "check-decl-axiom-parity-v5",
        str(tmp_path / "does_not_exist.lean"),
        "--axioms-stdout",
        str(ax_file),
        "--expected-count",
        "1",
    ])
    out = capsys.readouterr().out
    assert rc == 1
    payload = json.loads(out)
    assert payload["primary_code"] == "REJECT_FILE_READ_ERROR"


def test_file_mode_missing_axioms_file_read_error(tmp_path: pathlib.Path, capsys: pytest.CaptureFixture[str]) -> None:
    rc = main([
        "check-decl-axiom-parity-v5",
        str(CLI_SOUNDNESS_LEAN),
        "--axioms-stdout",
        str(tmp_path / "missing_axioms.out"),
        "--expected-count",
        "10",
    ])
    out = capsys.readouterr().out
    assert rc == 1
    payload = json.loads(out)
    assert payload["primary_code"] == "REJECT_FILE_READ_ERROR"
