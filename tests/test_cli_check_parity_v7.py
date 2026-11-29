"""Tests for `proofgate check-parity-v7` CLI subcommand (IS-AMAHOKA-8C45D6)."""
from __future__ import annotations

import json
import pathlib
import pytest

from proofgate.cli import main

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
CLI_V7_SOUNDNESS_LEAN = REPO_ROOT / "formal" / "ProofGateCliCheckParityV7Soundness.lean"

CLEAN_AXIOMS_12 = "\n".join([
    "'ProofGate.CliCheckParityV7.cli_v7_exit_zero_iff_accept' depends on axioms: [propext]",
    "'ProofGate.CliCheckParityV7.cli_v7_chr36_fail_closed' depends on axioms: [propext]",
    "'ProofGate.CliCheckParityV7.cli_v7_adversarial_demo_always_rejects' depends on axioms: [propext]",
    "'ProofGate.CliCheckParityV7.cli_v7_io_error_fail_closed' depends on axioms: [propext]",
    "'ProofGate.CliCheckParityV7.cli_v7_missing_axioms_stdout_fail_closed' depends on axioms: [propext]",
    "'ProofGate.CliCheckParityV7.cli_v7_zero_expected_count_fail_closed' depends on axioms: [propext]",
    "'ProofGate.CliCheckParityV7.cli_v7_univ_poly_count_mismatch_fail_closed' depends on axioms: [propext, Classical.choice, Quot.sound]",
    "'ProofGate.CliCheckParityV7.cli_v7_forged_private_receipt_fail_closed' depends on axioms: [propext]",
    "'ProofGate.CliCheckParityV7.cli_v7_parity_score_separation' depends on axioms: [propext, Classical.choice, Quot.sound]",
    "'ProofGate.CliCheckParityV7.cli_v7_strict_classical_monotonicity' depends on axioms: [propext, Classical.choice, Quot.sound]",
    "'ProofGate.CliCheckParityV7.cli_v7_no_classical_rejects_classical_axiom' depends on axioms: [propext]",
    "'ProofGate.CliCheckParityV7.cli_v7_sarif_zero_errors_iff_exit_zero' depends on axioms: [propext]",
]) + "\n"


def test_parser_registers_check_parity_v7_and_aliases(capsys: pytest.CaptureFixture[str]) -> None:
    for cmd in ("check-parity-v7", "parity-v7", "check-decl-axiom-parity-v7"):
        rc = main([cmd, "--self-test"])
        out = capsys.readouterr().out
        assert rc == 0
        assert json.loads(out)["verdict"] == "ACCEPT"


def test_self_test_json_and_sarif_out(tmp_path: pathlib.Path, capsys: pytest.CaptureFixture[str]) -> None:
    sarif_file = tmp_path / "parity_v7_selftest.sarif"
    rc = main(["check-parity-v7", "--self-test", "--sarif-out", str(sarif_file)])
    out = capsys.readouterr().out
    assert rc == 0
    assert chr(36) not in out
    payload = json.loads(out)
    assert payload["verdict"] == "ACCEPT"
    assert payload["passed"] is True
    assert payload["score_bps"] == 20000
    assert payload["module_version"] == "7.0.0"
    assert sarif_file.exists()
    sarif_text = sarif_file.read_text(encoding="utf-8")
    assert chr(36) not in sarif_text
    sarif_obj = json.loads(sarif_text)
    assert sarif_obj["version"] == "2.1.0"
    assert sarif_obj["runs"][0]["results"] == []


def test_alias_parity_v7_self_test_sarif(capsys: pytest.CaptureFixture[str]) -> None:
    rc = main(["parity-v7", "--self-test", "--format", "sarif"])
    out = capsys.readouterr().out
    assert rc == 0
    assert chr(36) not in out
    sarif_obj = json.loads(out)
    assert sarif_obj["version"] == "2.1.0"
    assert sarif_obj["runs"][0]["properties"]["verdict"] == "ACCEPT"


def test_self_test_junit_format(capsys: pytest.CaptureFixture[str]) -> None:
    rc = main(["check-parity-v7", "--self-test", "--format", "junit"])
    out = capsys.readouterr().out
    assert rc == 0
    assert chr(36) not in out
    assert "ProofGate.DeclAxiomParityV7" in out


def test_adversarial_demo_rejects_d29_to_d34(capsys: pytest.CaptureFixture[str]) -> None:
    rc = main(["check-parity-v7", "--adversarial-demo"])
    out = capsys.readouterr().out
    assert rc == 1
    assert chr(36) not in out
    payload = json.loads(out)
    assert payload["verdict"] == "REJECT"
    assert payload["passed"] is False
    assert payload["score_bps"] <= 7
    codes = {f["code"] for f in payload["findings"]}
    assert "PG-PARITY-SRC-KERNEL-API" in codes
    assert "PG-PARITY-SRC-ELAB-MACRO" in codes
    assert any(c.startswith("PG-PARITY-SORRY-AX:") for c in codes)


def test_file_mode_accepts_own_lean436_soundness_file(tmp_path: pathlib.Path, capsys: pytest.CaptureFixture[str]) -> None:
    ax_file = tmp_path / "axioms_v7.out"
    ax_file.write_text(CLEAN_AXIOMS_12, encoding="utf-8")
    rc = main([
        "check-parity-v7",
        str(CLI_V7_SOUNDNESS_LEAN),
        "--axioms-stdout",
        str(ax_file),
        "--expected-count",
        "12",
    ])
    out = capsys.readouterr().out
    assert rc == 0
    assert chr(36) not in out
    payload = json.loads(out)
    assert payload["verdict"] == "ACCEPT"
    assert payload["actual_theorem_count"] == 12
    assert payload["matched_receipt_count"] == 12
    assert payload["phantom_receipt_count"] == 0
    assert payload["score_bps"] == 20000


def test_file_mode_d29_univ_poly_and_d30_private_and_d34_spaced_path(
    tmp_path: pathlib.Path, capsys: pytest.CaptureFixture[str]
) -> None:
    lean_file = tmp_path / "d29_d30_d34.lean"
    lean_file.write_text(
        "namespace V7Cli\n"
        "theorem u_poly.{u} (α : Type u) (x : α) : x = x := rfl\n"
        "private theorem p_hidden : True := trivial\n"
        "end V7Cli\n",
        encoding="utf-8",
    )
    ax_ok = tmp_path / "ax_ok.out"
    ax_ok.write_text(
        "/tmp/my dir/Job.lean:2:0: info: 'V7Cli.u_poly' does not depend on any axioms\n"
        "/tmp/my dir/Job.lean:3:0: info: '_private.tmp.Job.0.V7Cli.p_hidden' does not depend on any axioms\n",
        encoding="utf-8",
    )
    rc_ok = main([
        "check-parity-v7",
        str(lean_file),
        "--axioms-stdout",
        str(ax_ok),
        "--expected-count",
        "2",
    ])
    out_ok = capsys.readouterr().out
    assert rc_ok == 0
    p_ok = json.loads(out_ok)
    assert p_ok["verdict"] == "ACCEPT"
    assert p_ok["score_bps"] == 20000

    ax_bad = tmp_path / "ax_bad.out"
    ax_bad.write_text(
        "/tmp/my dir/Job.lean:2:0: info: 'V7Cli.u_poly' depends on axioms: [sorryAx]\n"
        "/tmp/my dir/Job.lean:3:0: info: '_private.tmp.Job.0.V7Cli.p_hidden' does not depend on any axioms\n",
        encoding="utf-8",
    )
    rc_bad = main([
        "check-parity-v7",
        str(lean_file),
        "--axioms-stdout",
        str(ax_bad),
        "--expected-count",
        "2",
    ])
    out_bad = capsys.readouterr().out
    assert rc_bad == 1
    p_bad = json.loads(out_bad)
    assert p_bad["verdict"] == "REJECT"
    assert p_bad["score_bps"] == 1


def test_file_mode_no_classical_rejects_classical_choice(
    tmp_path: pathlib.Path, capsys: pytest.CaptureFixture[str]
) -> None:
    ax_file = tmp_path / "axioms_v7.out"
    ax_file.write_text(CLEAN_AXIOMS_12, encoding="utf-8")
    rc = main([
        "check-parity-v7",
        str(CLI_V7_SOUNDNESS_LEAN),
        "--axioms-stdout",
        str(ax_file),
        "--expected-count",
        "12",
        "--no-classical",
    ])
    out = capsys.readouterr().out
    assert rc == 1
    payload = json.loads(out)
    assert payload["verdict"] == "REJECT"
    assert payload["passed"] is False


def test_file_mode_missing_axioms_stdout_fail_closed(capsys: pytest.CaptureFixture[str]) -> None:
    rc = main(["check-parity-v7", str(CLI_V7_SOUNDNESS_LEAN), "--expected-count", "12"])
    out = capsys.readouterr().out
    assert rc == 1
    payload = json.loads(out)
    assert payload["primary_code"] == "REJECT_MISSING_AXIOMS_STDOUT"


def test_file_mode_nonpositive_expected_count_fail_closed(
    tmp_path: pathlib.Path, capsys: pytest.CaptureFixture[str]
) -> None:
    ax_file = tmp_path / "axioms_v7.out"
    ax_file.write_text(CLEAN_AXIOMS_12, encoding="utf-8")
    rc = main([
        "check-parity-v7",
        str(CLI_V7_SOUNDNESS_LEAN),
        "--axioms-stdout",
        str(ax_file),
        "--expected-count",
        "0",
    ])
    out = capsys.readouterr().out
    assert rc == 1
    payload = json.loads(out)
    assert payload["primary_code"] == "REJECT_INVALID_EXPECTED_COUNT"


def test_file_mode_missing_files_fail_closed(
    tmp_path: pathlib.Path, capsys: pytest.CaptureFixture[str]
) -> None:
    ax_file = tmp_path / "axioms_v7.out"
    ax_file.write_text(CLEAN_AXIOMS_12, encoding="utf-8")
    rc1 = main([
        "check-parity-v7",
        str(tmp_path / "nonexistent.lean"),
        "--axioms-stdout",
        str(ax_file),
        "--expected-count",
        "1",
    ])
    out1 = capsys.readouterr().out
    assert rc1 == 1
    assert json.loads(out1)["primary_code"] == "REJECT_FILE_READ_ERROR"

    rc2 = main([
        "check-parity-v7",
        str(CLI_V7_SOUNDNESS_LEAN),
        "--axioms-stdout",
        str(tmp_path / "nonexistent_axioms.out"),
        "--expected-count",
        "12",
    ])
    out2 = capsys.readouterr().out
    assert rc2 == 1
    assert json.loads(out2)["primary_code"] == "REJECT_FILE_READ_ERROR"
