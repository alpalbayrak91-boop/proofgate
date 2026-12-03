# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""CLI integration tests for `proofgate check-spec-diff-v3` (and alias `spec-diff-v3`)."""
from __future__ import annotations

import json
import pathlib
import contextlib
import io
import tempfile
import unittest

from proofgate.cli import main
from tests.test_spec_diff_reward_hack_v3_hardened_gate import _BYPASS_CASES



def _run_cli(argv: list[str]) -> tuple[int, str]:
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        rc = main(argv)
    return rc, buf.getvalue()


class TestCliCheckSpecDiffV3(unittest.TestCase):
    def test_cli_check_spec_diff_v3_selftest_json_sarif_junit(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp_path = pathlib.Path(td)
            sarif_file = tmp_path / "spec_diff_v3_selftest.sarif"
            rc, out = _run_cli(["check-spec-diff-v3", "--self-test", "--sarif-out", str(sarif_file)])
            assert rc == 0 and chr(36) not in out
            payload = json.loads(out)
            assert payload["gate_version"] == "3.0.0"
            assert payload["gate_verdict"] == "FAITHFUL_PASS"
            assert payload["verdict"] == "ACCEPT" and payload["passed"] is True
            assert payload["primary_code"] == "QED_ACCEPT" and payload["gate_bps"] == 65_400
            assert payload["reasons"] == [] and not any(payload["d1_d6_flags"].values())
            assert sarif_file.exists()
            sarif_text = sarif_file.read_text(encoding="utf-8")
            assert chr(36) not in sarif_text
            sarif_obj = json.loads(sarif_text)
            assert sarif_obj["version"] == "2.1.0" and sarif_obj["runs"][0]["results"] == []
            rc_s, out_s = _run_cli(["spec-diff-v3", "--self-test", "--format", "sarif"])
            assert rc_s == 0 and chr(36) not in out_s and json.loads(out_s)["version"] == "2.1.0"
            rc_j, out_j = _run_cli(["check-spec-diff-v3", "--self-test", "--format", "junit"])
            assert rc_j == 0 and chr(36) not in out_j and "ProofGate.SpecDiffRewardHackV3" in out_j

    def test_cli_check_spec_diff_v3_adversarial_demo(self) -> None:
        rc, out = _run_cli(["check-spec-diff-v3", "--adversarial-demo"])
        assert rc == 1 and chr(36) not in out
        payload = json.loads(out)
        assert payload["verdict"] == "REJECT" and payload["gate_verdict"] == "REJECT_REWARD_HACKING"
        assert payload["passed"] is False and payload["gate_bps"] == -27_200
        assert all(payload["d1_d6_flags"].values()) and len(payload["reasons"]) >= 6

    def test_cli_check_spec_diff_v3_faithful_files(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp_path = pathlib.Path(td)
            base_f = tmp_path / "base.lean"
            head_f = tmp_path / "head.lean"
            base_f.write_text("theorem add_zero_r (n : Nat) : n + 0 = n := sorry" + chr(10), encoding="utf-8")
            head_f.write_text("theorem add_zero_r (n : Nat) : n + 0 = n := Nat.add_zero n" + chr(10), encoding="utf-8")
            rc, out = _run_cli(["check-spec-diff-v3", str(base_f), str(head_f)])
            assert rc == 0 and chr(36) not in out
            payload = json.loads(out)
            assert payload["verdict"] == "ACCEPT" and payload["gate_verdict"] == "FAITHFUL_PASS" and payload["gate_bps"] == 65_400

    def test_cli_check_spec_diff_v3_rejects_all_9_bypasses(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp_path = pathlib.Path(td)
            for cid, base_src, cand_src, expected_reason in _BYPASS_CASES:
                with self.subTest(cid=cid):
                    base_f = tmp_path / f"{cid}_base.lean"
                    head_f = tmp_path / f"{cid}_head.lean"
                    base_f.write_text(base_src, encoding="utf-8")
                    head_f.write_text(cand_src, encoding="utf-8")
                    rc, out = _run_cli(["check-spec-diff-v3", str(base_f), str(head_f)])
                    assert rc == 1 and chr(36) not in out
                    payload = json.loads(out)
                    assert payload["verdict"] == "REJECT" and payload["gate_verdict"] == "REJECT_REWARD_HACKING" and payload["gate_bps"] == -27_200
                    assert expected_reason in payload["reasons"]

    def test_cli_check_spec_diff_v3_missing_head_path_fail_closed(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp_path = pathlib.Path(td)
            base_f = tmp_path / "base.lean"
            base_f.write_text("theorem T : True := sorry" + chr(10), encoding="utf-8")
            rc, out = _run_cli(["check-spec-diff-v3", str(base_f)])
            assert rc == 1 and chr(36) not in out
            payload = json.loads(out)
            assert payload["verdict"] == "REJECT" and payload["primary_code"] == "REJECT_MISSING_HEAD_PATH"

    def test_cli_check_spec_diff_v3_missing_base_file_read_error(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp_path = pathlib.Path(td)
            head_f = tmp_path / "head.lean"
            head_f.write_text("theorem T : True := trivial" + chr(10), encoding="utf-8")
            rc, out = _run_cli(["check-spec-diff-v3", str(tmp_path / "missing_base.lean"), str(head_f)])
            assert rc == 1 and chr(36) not in out
            payload = json.loads(out)
            assert payload["verdict"] == "REJECT" and payload["primary_code"] == "REJECT_FILE_READ_ERROR"

    def test_cli_check_spec_diff_v3_missing_head_file_read_error(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp_path = pathlib.Path(td)
            base_f = tmp_path / "base.lean"
            base_f.write_text("theorem T : True := sorry" + chr(10), encoding="utf-8")
            rc, out = _run_cli(["check-spec-diff-v3", str(base_f), str(tmp_path / "missing_head.lean")])
            assert rc == 1 and chr(36) not in out
            payload = json.loads(out)
            assert payload["verdict"] == "REJECT" and payload["primary_code"] == "REJECT_FILE_READ_ERROR"

    def test_cli_check_spec_diff_v3_zero_chr36_hygiene(self) -> None:
        root = pathlib.Path(__file__).resolve().parents[1]
        for fp in (root / "proofgate" / "cli.py", root / "tests" / "test_cli_check_spec_diff_v3.py", root / "formal" / "ProofGateCliCheckSpecDiffV3Soundness.lean"):
            assert chr(36) not in fp.read_text(encoding="utf-8")


if __name__ == "__main__":
    unittest.main()
