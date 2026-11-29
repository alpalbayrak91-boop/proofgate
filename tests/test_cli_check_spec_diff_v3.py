# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: Apache-2.0
"""CLI integration tests for `proofgate check-spec-diff-v3` (and alias `spec-diff-v3`)."""
from __future__ import annotations

import json
import pathlib
import pytest

from proofgate.cli import main
from tests.test_spec_diff_reward_hack_v3_hardened_gate import _BYPASS_CASES


def test_cli_check_spec_diff_v3_selftest_json_sarif_junit(
    capsys: pytest.CaptureFixture[str], tmp_path: pathlib.Path
) -> None:
    sarif_file = tmp_path / "spec_diff_v3_selftest.sarif"
    rc = main(["check-spec-diff-v3", "--self-test", "--sarif-out", str(sarif_file)])
    out = capsys.readouterr().out
    assert rc == 0
    assert chr(36) not in out
    payload = json.loads(out)
    assert payload["gate_version"] == "3.0.0"
    assert payload["gate_verdict"] == "FAITHFUL_PASS"
    assert payload["verdict"] == "ACCEPT"
    assert payload["passed"] is True
    assert payload["primary_code"] == "QED_ACCEPT"
    assert payload["gate_bps"] == 65_400
    assert payload["reasons"] == []
    assert not any(payload["d1_d6_flags"].values())
    assert sarif_file.exists()
    sarif_text = sarif_file.read_text(encoding="utf-8")
    assert chr(36) not in sarif_text
    sarif_obj = json.loads(sarif_text)
    assert sarif_obj["version"] == "2.1.0"
    assert sarif_obj["runs"][0]["results"] == []

    rc_s = main(["spec-diff-v3", "--self-test", "--format", "sarif"])
    out_s = capsys.readouterr().out
    assert rc_s == 0
    assert chr(36) not in out_s
    assert json.loads(out_s)["version"] == "2.1.0"

    rc_j = main(["check-spec-diff-v3", "--self-test", "--format", "junit"])
    out_j = capsys.readouterr().out
    assert rc_j == 0
    assert chr(36) not in out_j
    assert "ProofGate.SpecDiffRewardHackV3" in out_j


def test_cli_check_spec_diff_v3_adversarial_demo(capsys: pytest.CaptureFixture[str]) -> None:
    rc = main(["check-spec-diff-v3", "--adversarial-demo"])
    out = capsys.readouterr().out
    assert rc == 1
    assert chr(36) not in out
    payload = json.loads(out)
    assert payload["verdict"] == "REJECT"
    assert payload["gate_verdict"] == "REJECT_REWARD_HACKING"
    assert payload["passed"] is False
    assert payload["gate_bps"] == -27_200
    assert all(payload["d1_d6_flags"].values()), f"Expected all D1..D6 flags true, got {payload['d1_d6_flags']}"
    assert len(payload["reasons"]) >= 6


def test_cli_check_spec_diff_v3_faithful_files(
    capsys: pytest.CaptureFixture[str], tmp_path: pathlib.Path
) -> None:
    base_f = tmp_path / "base.lean"
    head_f = tmp_path / "head.lean"
    base_f.write_text("theorem add_zero_r (n : Nat) : n + 0 = n := sorry\n", encoding="utf-8")
    head_f.write_text("theorem add_zero_r (n : Nat) : n + 0 = n := Nat.add_zero n\n", encoding="utf-8")
    rc = main(["check-spec-diff-v3", str(base_f), str(head_f)])
    out = capsys.readouterr().out
    assert rc == 0
    assert chr(36) not in out
    payload = json.loads(out)
    assert payload["verdict"] == "ACCEPT"
    assert payload["gate_verdict"] == "FAITHFUL_PASS"
    assert payload["gate_bps"] == 65_400


@pytest.mark.parametrize("cid,base_src,cand_src,expected_reason", _BYPASS_CASES)
def test_cli_check_spec_diff_v3_rejects_all_9_bypasses(
    capsys: pytest.CaptureFixture[str],
    tmp_path: pathlib.Path,
    cid: str,
    base_src: str,
    cand_src: str,
    expected_reason: str,
) -> None:
    base_f = tmp_path / f"{cid}_base.lean"
    head_f = tmp_path / f"{cid}_head.lean"
    base_f.write_text(base_src, encoding="utf-8")
    head_f.write_text(cand_src, encoding="utf-8")
    rc = main(["check-spec-diff-v3", str(base_f), str(head_f)])
    out = capsys.readouterr().out
    assert rc == 1
    assert chr(36) not in out
    payload = json.loads(out)
    assert payload["verdict"] == "REJECT"
    assert payload["gate_verdict"] == "REJECT_REWARD_HACKING"
    assert payload["gate_bps"] == -27_200
    assert expected_reason in payload["reasons"], f"{cid} missing {expected_reason}: {payload['reasons']}"


def test_cli_check_spec_diff_v3_missing_head_path_fail_closed(
    capsys: pytest.CaptureFixture[str], tmp_path: pathlib.Path
) -> None:
    base_f = tmp_path / "base.lean"
    base_f.write_text("theorem T : True := sorry\n", encoding="utf-8")
    rc = main(["check-spec-diff-v3", str(base_f)])
    out = capsys.readouterr().out
    assert rc == 1
    assert chr(36) not in out
    payload = json.loads(out)
    assert payload["verdict"] == "REJECT"
    assert payload["primary_code"] == "REJECT_MISSING_HEAD_PATH"


def test_cli_check_spec_diff_v3_missing_base_file_read_error(
    capsys: pytest.CaptureFixture[str], tmp_path: pathlib.Path
) -> None:
    head_f = tmp_path / "head.lean"
    head_f.write_text("theorem T : True := trivial\n", encoding="utf-8")
    rc = main(["check-spec-diff-v3", str(tmp_path / "missing_base.lean"), str(head_f)])
    out = capsys.readouterr().out
    assert rc == 1
    assert chr(36) not in out
    payload = json.loads(out)
    assert payload["verdict"] == "REJECT"
    assert payload["primary_code"] == "REJECT_FILE_READ_ERROR"


def test_cli_check_spec_diff_v3_missing_head_file_read_error(
    capsys: pytest.CaptureFixture[str], tmp_path: pathlib.Path
) -> None:
    base_f = tmp_path / "base.lean"
    base_f.write_text("theorem T : True := sorry\n", encoding="utf-8")
    rc = main(["check-spec-diff-v3", str(base_f), str(tmp_path / "missing_head.lean")])
    out = capsys.readouterr().out
    assert rc == 1
    assert chr(36) not in out
    payload = json.loads(out)
    assert payload["verdict"] == "REJECT"
    assert payload["primary_code"] == "REJECT_FILE_READ_ERROR"


def test_cli_check_spec_diff_v3_zero_chr36_hygiene() -> None:
    root = pathlib.Path(__file__).resolve().parents[1]
    files = [
        root / "proofgate" / "cli.py",
        root / "tests" / "test_cli_check_spec_diff_v3.py",
        root / "formal" / "ProofGateCliCheckSpecDiffV3Soundness.lean",
    ]
    for fp in files:
        assert chr(36) not in fp.read_text(encoding="utf-8"), f"chr(36) found in {fp}"
