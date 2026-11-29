"""Tests for `proofgate check-parity-v8` CLI subcommand (D35-D40 closure, FLEX-202611290921-962EA9)."""
from __future__ import annotations

import json
import pathlib
import pytest

from proofgate.cli import main

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
CLI_V8_SOUNDNESS_LEAN = REPO_ROOT / "formal" / "ProofGateCliCheckParityV8Soundness.lean"

CLEAN_AXIOMS_16 = "\n".join([
    "'ProofGate.CliCheckParityV8.cli_v8_exit_zero_iff_accept' depends on axioms: [propext]",
    "'ProofGate.CliCheckParityV8.cli_v8_chr36_fail_closed' depends on axioms: [propext]",
    "'ProofGate.CliCheckParityV8.cli_v8_adversarial_demo_always_rejects' depends on axioms: [propext]",
    "'ProofGate.CliCheckParityV8.cli_v8_io_error_fail_closed' depends on axioms: [propext]",
    "'ProofGate.CliCheckParityV8.cli_v8_missing_lean_path_fail_closed' depends on axioms: [propext]",
    "'ProofGate.CliCheckParityV8.cli_v8_missing_axioms_stdout_fail_closed' depends on axioms: [propext]",
    "'ProofGate.CliCheckParityV8.cli_v8_zero_expected_count_fail_closed' depends on axioms: [propext]",
    "'ProofGate.CliCheckParityV8.cli_v8_count_mismatch_fail_closed' depends on axioms: [propext, Classical.choice, Quot.sound]",
    "'ProofGate.CliCheckParityV8.cli_v8_d35_raw0_desync_fail_closed' depends on axioms: [propext]",
    "'ProofGate.CliCheckParityV8.cli_v8_d36_nonbol_syntax_fail_closed' depends on axioms: [propext]",
    "'ProofGate.CliCheckParityV8.cli_v8_d37_bare_kernel_api_fail_closed' depends on axioms: [propext]",
    "'ProofGate.CliCheckParityV8.cli_v8_d38_guard_dbg_trace_fail_closed' depends on axioms: [propext]",
    "'ProofGate.CliCheckParityV8.cli_v8_d39_unparsed_multicolon_receipt_fail_closed' depends on axioms: [propext]",
    "'ProofGate.CliCheckParityV8.cli_v8_d40_phantom_sorry_fail_closed_even_non_strict' depends on axioms: [propext]",
    "'ProofGate.CliCheckParityV8.cli_v8_parity_score_separation' depends on axioms: [propext, Classical.choice, Quot.sound]",
    "'ProofGate.CliCheckParityV8.cli_v8_sarif_zero_errors_iff_exit_zero' depends on axioms: [propext]",
]) + "\n"


def test_parser_registers_check_parity_v8_and_aliases(capsys: pytest.CaptureFixture[str]) -> None:
    for cmd in ("check-parity-v8", "parity-v8", "check-decl-axiom-parity-v8", "decl-axiom-parity-v8"):
        rc = main([cmd, "--self-test"])
        out = capsys.readouterr().out
        assert rc == 0
        assert chr(36) not in out
        payload = json.loads(out)
        assert payload["verdict"] == "ACCEPT"
        assert payload["module_version"] == "8.0.0"


def test_self_test_json_and_sarif_out(tmp_path: pathlib.Path, capsys: pytest.CaptureFixture[str]) -> None:
    sarif_file = tmp_path / "parity_v8_selftest.sarif"
    rc = main(["check-parity-v8", "--self-test", "--sarif-out", str(sarif_file)])
    out = capsys.readouterr().out
    assert rc == 0
    assert chr(36) not in out
    payload = json.loads(out)
    assert payload["verdict"] == "ACCEPT"
    assert payload["passed"] is True
    assert payload["score_bps"] == 20000
    assert payload["module_version"] == "8.0.0"
    assert payload["self_test"]["d35_to_d40_closed"] is True
    assert sarif_file.exists()
    sarif_text = sarif_file.read_text(encoding="utf-8")
    assert chr(36) not in sarif_text
    sarif_obj = json.loads(sarif_text)
    assert sarif_obj["version"] == "2.1.0"
    assert sarif_obj["runs"][0]["tool"]["driver"]["name"] == "ProofGate.DeclAxiomParityGateV8"
    assert sarif_obj["runs"][0]["results"] == []


def test_alias_parity_v8_self_test_sarif_and_junit(capsys: pytest.CaptureFixture[str]) -> None:
    rc_s = main(["parity-v8", "--self-test", "--format", "sarif"])
    out_s = capsys.readouterr().out
    assert rc_s == 0
    assert chr(36) not in out_s
    sarif_obj = json.loads(out_s)
    assert sarif_obj["version"] == "2.1.0"
    assert sarif_obj["runs"][0]["properties"]["verdict"] == "ACCEPT"

    rc_j = main(["check-parity-v8", "--self-test", "--format", "junit"])
    out_j = capsys.readouterr().out
    assert rc_j == 0
    assert chr(36) not in out_j
    assert "ProofGate.DeclAxiomParityV8" in out_j


def test_adversarial_demo_rejects_d35_to_d40(capsys: pytest.CaptureFixture[str]) -> None:
    rc = main(["check-parity-v8", "--adversarial-demo"])
    out = capsys.readouterr().out
    assert rc == 1
    assert chr(36) not in out
    payload = json.loads(out)
    assert payload["verdict"] == "REJECT"
    assert payload["passed"] is False
    assert payload["score_bps"] == 1
    codes = {f["code"] for f in payload["findings"]}
    assert "PG-PARITY-SRC-SORRY" in codes
    assert "PG-PARITY-SRC-ELAB-MACRO" in codes
    assert "PG-PARITY-SRC-KERNEL-API" in codes
    assert "PG-PARITY-SRC-EVAL-SPOOF" in codes
    assert "PG-PARITY-SRC-DBG-TRACE" in codes
    assert "PG-PARITY-SORRY-AX:sorryAx" in codes
    assert "PG-PARITY-PHANTOM-SORRY-AX:sorryAx" in codes


def test_file_mode_accepts_own_lean436_soundness_file(tmp_path: pathlib.Path, capsys: pytest.CaptureFixture[str]) -> None:
    ax_file = tmp_path / "axioms_v8.out"
    ax_file.write_text(CLEAN_AXIOMS_16, encoding="utf-8")
    rc = main([
        "check-parity-v8",
        str(CLI_V8_SOUNDNESS_LEAN),
        "--axioms-stdout",
        str(ax_file),
        "--expected-count",
        "16",
    ])
    out = capsys.readouterr().out
    assert rc == 0
    assert chr(36) not in out
    payload = json.loads(out)
    assert payload["verdict"] == "ACCEPT"
    assert payload["actual_theorem_count"] == 16
    assert payload["matched_receipt_count"] == 16
    assert payload["phantom_receipt_count"] == 0
    assert payload["score_bps"] == 20000


def test_file_mode_d39_multicolon_and_d40_phantom_sorry_non_strict(
    tmp_path: pathlib.Path, capsys: pytest.CaptureFixture[str]
) -> None:
    lean_file = tmp_path / "d39_d40.lean"
    lean_file.write_text(
        "namespace V8Cli\n"
        "theorem t_win : True := trivial\n"
        "theorem t_uri : True := trivial\n"
        "end V8Cli\n",
        encoding="utf-8",
    )
    ax_ok = tmp_path / "ax_ok.out"
    ax_ok.write_text(
        "C:\\work\\Job.lean:2:0: info: 'V8Cli.t_win' does not depend on any axioms\n"
        "file:///tmp/Job.lean:3:0: info: 'V8Cli.t_uri' does not depend on any axioms\n",
        encoding="utf-8",
    )
    rc_ok = main([
        "check-parity-v8",
        str(lean_file),
        "--axioms-stdout",
        str(ax_ok),
        "--expected-count",
        "2",
    ])
    out_ok = capsys.readouterr().out
    assert rc_ok == 0
    assert json.loads(out_ok)["score_bps"] == 20000

    ax_d40 = tmp_path / "ax_d40.out"
    ax_d40.write_text(
        "C:\\work\\Job.lean:2:0: info: 'V8Cli.t_win' does not depend on any axioms\n"
        "file:///tmp/Job.lean:3:0: info: 'V8Cli.t_uri' does not depend on any axioms\n"
        "file:///tmp/Job.lean:4:0: info: 'V8Cli.helper_def' depends on axioms: [sorryAx]\n",
        encoding="utf-8",
    )
    rc_d40 = main([
        "check-parity-v8",
        str(lean_file),
        "--axioms-stdout",
        str(ax_d40),
        "--expected-count",
        "2",
        "--allow-phantom-receipts",
    ])
    out_d40 = capsys.readouterr().out
    assert rc_d40 == 1
    p_d40 = json.loads(out_d40)
    assert p_d40["verdict"] == "REJECT"
    assert p_d40["score_bps"] == 1
    assert any(f["code"] == "PG-PARITY-PHANTOM-SORRY-AX:sorryAx" for f in p_d40["findings"])


def test_file_mode_no_classical_rejects_classical_choice(
    tmp_path: pathlib.Path, capsys: pytest.CaptureFixture[str]
) -> None:
    ax_file = tmp_path / "axioms_v8.out"
    ax_file.write_text(CLEAN_AXIOMS_16, encoding="utf-8")
    rc = main([
        "check-parity-v8",
        str(CLI_V8_SOUNDNESS_LEAN),
        "--axioms-stdout",
        str(ax_file),
        "--expected-count",
        "16",
        "--no-classical",
    ])
    out = capsys.readouterr().out
    assert rc == 1
    payload = json.loads(out)
    assert payload["verdict"] == "REJECT"
    assert payload["passed"] is False


def test_file_mode_fail_closed_missing_args_and_io_errors(
    tmp_path: pathlib.Path, capsys: pytest.CaptureFixture[str]
) -> None:
    ax_file = tmp_path / "axioms_v8.out"
    ax_file.write_text(CLEAN_AXIOMS_16, encoding="utf-8")

    rc_no_path = main(["check-parity-v8", "--axioms-stdout", str(ax_file), "--expected-count", "16"])
    assert rc_no_path == 1
    assert json.loads(capsys.readouterr().out)["primary_code"] == "REJECT_MISSING_LEAN_PATH"

    rc_no_ax = main(["check-parity-v8", str(CLI_V8_SOUNDNESS_LEAN), "--expected-count", "16"])
    assert rc_no_ax == 1
    assert json.loads(capsys.readouterr().out)["primary_code"] == "REJECT_MISSING_AXIOMS_STDOUT"

    rc_zero = main([
        "check-parity-v8", str(CLI_V8_SOUNDNESS_LEAN), "--axioms-stdout", str(ax_file), "--expected-count", "0"
    ])
    assert rc_zero == 1
    assert json.loads(capsys.readouterr().out)["primary_code"] == "REJECT_INVALID_EXPECTED_COUNT"

    rc_no_lean = main([
        "check-parity-v8", str(tmp_path / "missing.lean"), "--axioms-stdout", str(ax_file), "--expected-count", "1"
    ])
    assert rc_no_lean == 1
    assert json.loads(capsys.readouterr().out)["primary_code"] == "REJECT_FILE_READ_ERROR"

    rc_no_ax_file = main([
        "check-parity-v8", str(CLI_V8_SOUNDNESS_LEAN), "--axioms-stdout", str(tmp_path / "missing.out"), "--expected-count", "16"
    ])
    assert rc_no_ax_file == 1
    assert json.loads(capsys.readouterr().out)["primary_code"] == "REJECT_FILE_READ_ERROR"
