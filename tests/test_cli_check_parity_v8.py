"""CLI integration tests for ProofGate check-parity-v8 (DeclAxiomParity v8.0.0, D35-D40)."""

from __future__ import annotations

import json
import pathlib

from proofgate.cli import main, run_cli_self_test


def test_cli_self_test_includes_parity_v8():
    st = run_cli_self_test()
    assert st["all_pass"] is True
    assert st["checks"]["decl_axiom_parity_v8"] is True


def test_cli_check_parity_v8_accept_json_and_sarif(tmp_path: pathlib.Path, capsys):
    lean_file = tmp_path / "Clean.lean"
    lean_file.write_text("namespace C\ntheorem t1 : True := trivial\nend C\n", encoding="utf-8")
    ax_file = tmp_path / "axioms.txt"
    ax_file.write_text("'C.t1' does not depend on any axioms\n", encoding="utf-8")
    sarif_out = tmp_path / "out.sarif.json"

    rc = main([
        "check-parity-v8",
        str(lean_file),
        "--axioms-stdout",
        str(ax_file),
        "--expected-count",
        "1",
        "--sarif",
        str(sarif_out),
    ])
    assert rc == 0
    payload = json.loads(capsys.readouterr().out)
    assert payload["verdict"] == "ACCEPT"
    assert payload["passed"] is True
    assert payload["score_bps"] == 20000
    assert payload["coverage_bps"] == 10000
    assert payload["module_version"] == "8.0.0"
    sarif_doc = json.loads(sarif_out.read_text(encoding="utf-8"))
    assert sarif_doc["version"] == "2.1.0"
    assert sarif_doc["runs"][0]["tool"]["driver"]["version"] == "8.0.0"


def test_cli_check_parity_v8_rejects_d35_and_emits_sarif_and_junit(tmp_path: pathlib.Path, capsys):
    lean_file = tmp_path / "D35.lean"
    lean_file.write_text(
        'namespace D35\ndef s : String := r"\\"\ntheorem hidden_sorry : False := sorry\n-- "\ntheorem t_ok : True := trivial\nend D35\n',
        encoding="utf-8",
    )
    ax_file = tmp_path / "axioms.txt"
    ax_file.write_text("'D35.t_ok' does not depend on any axioms\n", encoding="utf-8")

    rc = main([
        "check-decl-axiom-parity-v8",
        str(lean_file),
        "--axioms-stdout",
        str(ax_file),
        "--expected-count",
        "1",
        "--format",
        "sarif",
    ])
    assert rc == 1
    sarif = json.loads(capsys.readouterr().out)
    rule_ids = [r["ruleId"] for r in sarif["runs"][0]["results"]]
    assert "PG-PARITY-SRC-SORRY" in rule_ids

    rc_j = main([
        "decl-axiom-parity-v8",
        str(lean_file),
        "--axioms-stdout",
        str(ax_file),
        "--expected-count",
        "1",
        "--format",
        "junit",
    ])
    assert rc_j == 1
    xml_out = capsys.readouterr().out
    assert "ProofGate.DeclAxiomParityV8" in xml_out
    assert "PG-PARITY-SRC-SORRY" in xml_out


def test_cli_check_parity_v8_d40_lenient_phantom_still_rejects_sorry(tmp_path: pathlib.Path, capsys):
    lean_file = tmp_path / "D40.lean"
    lean_file.write_text("namespace D40\ntheorem t40 : True := trivial\nend D40\n", encoding="utf-8")
    ax_file = tmp_path / "axioms.txt"
    ax_file.write_text(
        "'D40.t40' does not depend on any axioms\n'D40.helper_def' depends on axioms: [sorryAx]\n",
        encoding="utf-8",
    )
    rc = main([
        "check-parity-v8",
        str(lean_file),
        "--axioms-stdout",
        str(ax_file),
        "--expected-count",
        "1",
        "--lenient-phantom-receipts",
    ])
    assert rc == 1
    payload = json.loads(capsys.readouterr().out)
    assert payload["passed"] is False
    assert payload["score_bps"] == 1


def test_cli_check_parity_v8_d39_windows_and_uri_paths_accept(tmp_path: pathlib.Path, capsys):
    lean_file = tmp_path / "D39.lean"
    lean_file.write_text("namespace D39\ntheorem t39 : True := trivial\nend D39\n", encoding="utf-8")
    ax_file = tmp_path / "axioms.txt"
    ax_file.write_text("C:\\work\\Job.lean:4:0: info: 'D39.t39' does not depend on any axioms\n", encoding="utf-8")
    rc = main([
        "check-parity-v8",
        str(lean_file),
        "--axioms-stdout",
        str(ax_file),
        "--expected-count",
        "1",
    ])
    assert rc == 0
    payload = json.loads(capsys.readouterr().out)
    assert payload["passed"] is True
    assert payload["score_bps"] == 20000
