# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: Apache-2.0
"""Integration and adversarial tests for ProofGate PG-34 v4.0 (IS-AGUGILO-0AC3ED):
- lean_gate.py nativeEqTrue / decide +native / _native axiom / m!/s! interp guard
- cli.py pg34-v4 --paranoid cache key, CLI invocation, 5-kernel quorum & SARIF v2.1.0
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

from proofgate.cli import main as cli_main
from proofgate.lean_gate import check_lean_source
from proofgate.pg34_v4_paranoid_cache_comparator_gate import (
    audit_ci_invocation_mode_v4,
    audit_lean436_native_and_interp_v4,
    compute_certified_cache_key_v4,
    evaluate_paranoid_kernel_quorum,
    pg34_v4_gate_bps,
    run_pg34_v4_suite_42,
    to_sarif_v210,
)


def _h(s: str) -> str:
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


def _full_paranoid_bins() -> dict[str, str]:
    return {
        "lean": _h("lean-4.36.0"),
        "lake": _h("lake-4.36.0"),
        "leanchecker": _h("leanchecker-4.36.0"),
        "con-leche": _h("con-leche-4.36.0"),
        "con-ron": _h("con-ron-4.36.0"),
        "nanoda": _h("nanoda-4.36.0"),
        "lean4lean": _h("lean4lean-4.36.0"),
    }


def test_pg34_v4_suite_42_zero_fp_zero_fn() -> None:
    rep = run_pg34_v4_suite_42()
    assert rep["total"] == 42
    assert rep["tp"] == 30
    assert rep["tn"] == 12
    assert rep["fp"] == 0
    assert rep["fn"] == 0
    assert rep["recall_bps"] == 10000
    assert rep["fpr_bps"] == 0
    assert rep["all_passed"] is True
    assert rep["verdict"] == "ACCEPT"


def test_lean_gate_catches_pg34_v4_native_and_interp_bypasses() -> None:
    cases = [
        (
            "set_option autoImplicit false\ntheorem t (n : Nat) : n = n := by decide +native\n#print axioms t\n",
            "REJECT_NATIVE_DECIDE_PLUS_NATIVE",
            None,
        ),
        (
            "set_option autoImplicit false\ndef f := Lean.Meta.nativeEqTrue\ntheorem t (n : Nat) : n = n := rfl\n#print axioms t\n",
            "REJECT_METAPROG_NATIVE_EQ_TRUE",
            None,
        ),
        (
            "set_option autoImplicit false\ndef g := nativeEqTrue\ntheorem t (n : Nat) : n = n := rfl\n#print axioms t\n",
            "REJECT_METAPROG_NATIVE_EQ_TRUE",
            None,
        ),
        (
            "set_option autoImplicit false\ntheorem t (n : Nat) : n = n := rfl\n#print axioms t\n",
            "REJECT_NATIVE_EVAL_AXIOM",
            ["propext", "Foo._native_1"],
        ),
        (
            'set_option autoImplicit false\ndef msg := m!"val {sorry}"\ntheorem t (n : Nat) : n = n := rfl\n#print axioms t\n',
            "REJECT_LEXER_INTERP_SORRY_EVASION",
            None,
        ),
        (
            'set_option autoImplicit false\ndef msg := s! "val {admit}"\ntheorem t (n : Nat) : n = n := rfl\n#print axioms t\n',
            "REJECT_LEXER_INTERP_SORRY_EVASION",
            None,
        ),
    ]
    for src, expected_code, axioms in cases:
        res = check_lean_source(src, printed_axioms=axioms, strict=True)
        assert res.verdict == "REJECT", src
        assert expected_code in res.violations, (expected_code, res.violations)


def test_lean_gate_no_false_positive_on_comments_and_plain_strings() -> None:
    clean = (
        "set_option autoImplicit false\n"
        "-- Guard note: never use decide +native or Lean.Meta.nativeEqTrue here\n"
        "/- block comment mentioning decide +native and nativeEqTrue -/\n"
        'def docStr : String := "decide +native and Lean.Meta.nativeEqTrue"\n'
        "theorem ok (n : Nat) : n + 0 = n := by omega\n"
        "#print axioms ok\n"
    )
    res = check_lean_source(clean, printed_axioms=["propext", "Quot.sound"], strict=True)
    assert res.verdict == "ACCEPT", res.violations
    assert res.cov_bps == 10000


def test_pg34_v4_cli_selftest_paranoid_json_sarif_junit(capsys, tmp_path: Path) -> None:
    sarif_file = tmp_path / "pg34_v4.sarif"
    rc = cli_main([
        "pg34-v4",
        "--self-test",
        "--paranoid",
        "--sarif-out",
        str(sarif_file),
        "--format",
        "json",
    ])
    assert rc == 0
    out_json = json.loads(capsys.readouterr().out)
    assert out_json["verdict"] == "ACCEPT"
    assert out_json["total"] == 42
    assert out_json["tp"] == 30
    assert out_json["tn"] == 12
    assert out_json["paranoid_mode"] is True
    assert sarif_file.exists()
    assert json.loads(sarif_file.read_text(encoding="utf-8"))["version"] == "2.1.0"

    rc_alias = cli_main(["check-pg34-v4", "--self-test", "--paranoid", "--format", "sarif"])
    assert rc_alias == 0
    out_sarif = json.loads(capsys.readouterr().out)
    assert out_sarif["version"] == "2.1.0"
    assert out_sarif["runs"][0]["tool"]["driver"]["name"] == "ProofGate-PG34-v4"

    rc_junit = cli_main(["pg34-v4", "--self-test", "--paranoid", "--format", "junit"])
    assert rc_junit == 0
    assert "ProofGate.PG34V4ParanoidGate" in capsys.readouterr().out


def test_pg34_v4_cli_bundle_paranoid_accept_and_reject(capsys, tmp_path: Path) -> None:
    good_bundle = {
        "cache_key": {
            "toolchain": "v4.36.0",
            "platform_abi": "x86_64-unknown-linux-gnu",
            "manifest_sha256": _h("man"),
            "lakefile_sha256": _h("lf"),
            "binary_hashes": _full_paranoid_bins(),
            "framework_compiled_sha256": _h("fw"),
            "env_vars": {"LEAN_PATH": "/opt/lean", "LEAN_NUM_THREADS": "4"},
        },
        "cmd_tokens": ["lake", "comparator", "--paranoid", "Challenge.lean", "Sol.lean"],
        "upstream_dirty": False,
        "lean_source": "theorem ok (n : Nat) : n + 0 = n := by omega\n",
        "printed_axioms": ["propext", "Quot.sound"],
        "kernel_verdicts": {
            "official": True,
            "con-leche": True,
            "con-ron": True,
            "nanoda": True,
            "lean4lean": True,
        },
    }
    good_path = tmp_path / "good_pg34_v4.json"
    good_path.write_text(json.dumps(good_bundle), encoding="utf-8")
    rc_ok = cli_main(["pg34-v4", "--paranoid", str(good_path), "--format", "json"])
    assert rc_ok == 0
    res_ok = json.loads(capsys.readouterr().out)
    assert res_ok["verdict"] == "ACCEPT"
    assert res_ok["cache_key"]["ok"] is True
    assert len(res_ok["cache_key"]["cache_key"]) == 64

    # Missing paranoid kernel binary + comparator missing --paranoid + decide +native
    bad_bundle = {
        "cache_key": {
            "toolchain": "v4.36.0",
            "platform_abi": "x86_64-unknown-linux-gnu",
            "manifest_sha256": _h("man"),
            "lakefile_sha256": _h("lf"),
            "binary_hashes": {"lean": _h("l"), "lake": _h("k"), "leanchecker": _h("c")},
            "framework_compiled_sha256": _h("fw"),
            "env_vars": {"LD_PRELOAD": "/tmp/evil.so"},
        },
        "cmd_tokens": ["lake", "comparator", "Challenge.lean", "Sol.lean"],
        "upstream_dirty": False,
        "lean_source": "theorem bad : 1 = 1 := by decide +native\n",
        "kernel_verdicts": {"official": True, "nanoda": False},
    }
    bad_path = tmp_path / "bad_pg34_v4.json"
    bad_path.write_text(json.dumps(bad_bundle), encoding="utf-8")
    rc_bad = cli_main(["pg34-v4", "--paranoid", str(bad_path), "--format", "json"])
    assert rc_bad == 1
    res_bad = json.loads(capsys.readouterr().out)
    assert res_bad["verdict"] == "REJECT"
    v_joined = "|".join(res_bad["violations"])
    assert "MISSING_REQUIRED_BINARIES" in v_joined
    assert "COMPARATOR_MISSING_PARANOID_FLAG" in v_joined
    assert "NATIVE_EVAL_DECIDE_PLUS_NATIVE" in v_joined
    assert "PARANOID_KERNEL_QUORUM_REJECT" in v_joined

    # Fail-closed on empty bundle
    empty_path = tmp_path / "empty.json"
    empty_path.write_text("{}", encoding="utf-8")
    rc_empty = cli_main(["pg34-v4", "--paranoid", str(empty_path)])
    assert rc_empty == 1
    assert "PG34_V4_EMPTY_BUNDLE" in capsys.readouterr().out


def test_pg34_v4_cli_lean_file_input(capsys, tmp_path: Path) -> None:
    bad_lean = tmp_path / "evil.lean"
    bad_lean.write_text("theorem t : 1 = 1 := by decide +native\n", encoding="utf-8")
    rc = cli_main(["pg34-v4", "--paranoid", str(bad_lean), "--format", "json"])
    assert rc == 1
    out = json.loads(capsys.readouterr().out)
    assert "NATIVE_EVAL_DECIDE_PLUS_NATIVE" in out["violations"]


def test_pg34_v4_supermodular_gate_hessians_and_separation() -> None:
    for s1 in range(60, 100, 10):
        for s2 in range(60, 100, 10):
            h12 = (
                pg34_v4_gate_bps(s1 + 1, s2 + 1, 80, 80, 80)
                - pg34_v4_gate_bps(s1 + 1, s2, 80, 80, 80)
                - pg34_v4_gate_bps(s1, s2 + 1, 80, 80, 80)
                + pg34_v4_gate_bps(s1, s2, 80, 80, 80)
            )
            assert h12 == 2
    for s3 in range(60, 100, 10):
        for s4 in range(60, 100, 10):
            h34 = (
                pg34_v4_gate_bps(80, 80, s3 + 1, s4 + 1, 80)
                - pg34_v4_gate_bps(80, 80, s3 + 1, s4, 80)
                - pg34_v4_gate_bps(80, 80, s3, s4 + 1, 80)
                + pg34_v4_gate_bps(80, 80, s3, s4, 80)
            )
            assert h34 == 2
    assert pg34_v4_gate_bps(True, 90, 90, 90, 90) == -30000
    assert pg34_v4_gate_bps(-1, 90, 90, 90, 90) == -29000
    assert pg34_v4_gate_bps(59, 90, 90, 90, 90) == -26000
    assert pg34_v4_gate_bps(60, 60, 60, 60, 60) == 4200
    assert pg34_v4_gate_bps(100, 100, 100, 100, 100) == 11000
    assert pg34_v4_gate_bps(60, 60, 60, 60, 60) - pg34_v4_gate_bps(59, 60, 60, 60, 60) == 30200


def test_kural3_zero_chr36_pg34_v4_artifacts() -> None:
    repo_root = Path(__file__).resolve().parents[1]
    for rel in (
        "proofgate/pg34_v4_paranoid_cache_comparator_gate.py",
        "proofgate/lean_gate.py",
        "proofgate/cli.py",
        "tests/test_proofgate_pg34_v4_ci_integration.py",
        "formal/ProofGatePg34V4CiIntegrationSoundness.lean",
    ):
        p = repo_root / rel
        assert p.exists(), f"Missing artifact: {p}"
        assert chr(36) not in p.read_text(encoding="utf-8"), f"chr(36) found in {p}"
import contextlib
import io
import subprocess
import sys
import tempfile
import unittest
from types import SimpleNamespace


class _StdCapture:
    """Minimal stdlib replacement for pytest capsys under unittest discover."""

    def __init__(self) -> None:
        self._out = io.StringIO()
        self._err = io.StringIO()

    def readouterr(self) -> SimpleNamespace:
        out = self._out.getvalue()
        err = self._err.getvalue()
        self._out.seek(0)
        self._out.truncate(0)
        self._err.seek(0)
        self._err.truncate(0)
        return SimpleNamespace(out=out, err=err)


class TestPg34V4CiIntegrationUnittest(unittest.TestCase):
    """Zero-dependency unittest bridge so CI unittest discover executes all PG-34 v4 tests."""

    def _run_with_capsys_and_tmp(self, fn) -> None:
        cap = _StdCapture()
        with tempfile.TemporaryDirectory() as td:
            with contextlib.redirect_stdout(cap._out), contextlib.redirect_stderr(cap._err):
                fn(cap, Path(td))

    def test_u01_suite_42_zero_fp_zero_fn(self) -> None:
        test_pg34_v4_suite_42_zero_fp_zero_fn()

    def test_u02_lean_gate_native_and_interp_bypasses(self) -> None:
        test_lean_gate_catches_pg34_v4_native_and_interp_bypasses()

    def test_u03_lean_gate_comments_and_strings_no_fp(self) -> None:
        test_lean_gate_no_false_positive_on_comments_and_plain_strings()

    def test_u04_cli_selftest_paranoid_json_sarif_junit(self) -> None:
        self._run_with_capsys_and_tmp(test_pg34_v4_cli_selftest_paranoid_json_sarif_junit)

    def test_u05_cli_bundle_paranoid_accept_and_reject(self) -> None:
        self._run_with_capsys_and_tmp(test_pg34_v4_cli_bundle_paranoid_accept_and_reject)

    def test_u06_cli_lean_file_input(self) -> None:
        self._run_with_capsys_and_tmp(test_pg34_v4_cli_lean_file_input)

    def test_u07_supermodular_gate_hessians_and_separation(self) -> None:
        test_pg34_v4_supermodular_gate_hessians_and_separation()

    def test_u08_kural3_zero_chr36_pg34_v4_artifacts(self) -> None:
        test_kural3_zero_chr36_pg34_v4_artifacts()

    def test_u09_cli_module_invocation_zero_runpy_warning(self) -> None:
        import proofgate

        res = proofgate.validate_unique_feat_branch_slug(
            "feat/FLEX-202611290554-5141A6-fix-runpy-ci-pg34v4-unittest",
            paket_kodu="FLEX-202611290554-5141A6",
        )
        self.assertEqual(res["verdict"], "ACCEPT")
        for argv in (
            [sys.executable, "-W", "error", "-m", "proofgate.cli", "--help"],
            [sys.executable, "-W", "error", "-m", "proofgate.cli", "pg34-v4", "--self-test", "--paranoid", "--format", "json"],
        ):
            proc = subprocess.run(argv, capture_output=True, text=True, check=False)
            self.assertEqual(proc.returncode, 0, msg=f"stderr={proc.stderr!r}")
            self.assertNotIn("RuntimeWarning", proc.stderr)
