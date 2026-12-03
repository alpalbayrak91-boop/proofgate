# SPDX-License-Identifier: MIT
"""Adversarial, regression, Pure-AST, and 10,000-trial PBT suite for ProofGate ActionRunner v2.0.0."""
from __future__ import annotations

import ast
import contextlib
import inspect
import io
import json
import os
import pathlib
import random
import tempfile


import proofgate.action_runner as legacy_ar
from proofgate.action_runner_v2_hardened_gate import (
    audit_spec_diff_files_v2,
    compute_action_runner_v2_cert_sha256,
    parse_strict_bool_v2,
    parse_tcp_port_v2,
    proofgate_action_runner_v2_6ring_gate_bps,
    run_from_env_v2,
    safe_invoke_cli_v2,
    validate_safe_path_v2,
)


def _run_capture_v2(env: dict[str, str], **kwargs) -> tuple[int, dict]:
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        rc = run_from_env_v2(environ=env, **kwargs)
    text = buf.getvalue().strip()
    return rc, json.loads(text)


import unittest

class TestActionRunnerV2HardenedGate(unittest.TestCase):
    def test_d1_argv_help_bool_coercion_and_unhandled_exception_closed(self) -> None:
        # Legacy repro: bool False coerced to 0
        orig = legacy_ar.cli_main
        try:
            legacy_ar.cli_main = lambda _args: False
            assert legacy_ar._invoke_cli_safe(["check-lean", "x.lean"]) == 0
        finally:
            legacy_ar.cli_main = orig

        # v2 closure: argv --help rejected, bool False rejected, SystemExit(0) rejected, RuntimeError rejected
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc_help = run_from_env_v2(argv=["check-lean", "--help"])
        assert rc_help == 1
        assert json.loads(buf.getvalue())["primary_code"] == "REJECT_ACTION_HELP_FLAG_BYPASS"

        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc_bool = safe_invoke_cli_v2(["check-lean", "x.lean"], cli_fn=lambda _a: False)
        assert rc_bool == 1
        assert json.loads(buf.getvalue())["primary_code"] == "REJECT_ACTION_INVALID_RETURN_CODE"

        def _raise_sysexit0(_a: list[str]) -> int:
            raise SystemExit(0)

        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc_se0 = safe_invoke_cli_v2(["check-lean", "x.lean"], cli_fn=_raise_sysexit0)
        assert rc_se0 == 1
        assert json.loads(buf.getvalue())["primary_code"] == "REJECT_ACTION_UNEXPECTED_SYSTEM_EXIT"

        def _raise_err(_a: list[str]) -> int:
            raise RuntimeError("boom")

        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc_exc = safe_invoke_cli_v2(["check-lean", "x.lean"], cli_fn=_raise_err)
        assert rc_exc == 1
        assert json.loads(buf.getvalue())["primary_code"] == "REJECT_ACTION_UNHANDLED_EXCEPTION"


    def test_d2_port_smuggling_and_http_cli_conflict_closed(self) -> None:
        # Legacy accepts +8080, 8_080, Arabic-Indic 8080
        assert legacy_ar._parse_tcp_port("+8080")[0] == 8080
        assert legacy_ar._parse_tcp_port("8_080")[0] == 8080
        assert legacy_ar._parse_tcp_port("\u0668\u0660\u0668\u0660")[0] == 8080

        # v2 rejects all non-canonical ports
        for bad in ("+8080", "-80", "8_080", "08080", "0", "65536", "\u0668\u0660\u0668\u0660", ""):
            assert parse_tcp_port_v2(bad)[0] is None
        assert parse_tcp_port_v2("8080") == (8080, None)
        assert parse_tcp_port_v2("1") == (1, None)
        assert parse_tcp_port_v2("65535") == (65535, None)

        # HTTP + INPUT_TARGET conflict rejected
        rc, obj = _run_capture_v2({"K_SERVICE": "proofgate-prod", "INPUT_TARGET": "foo.lean"})
        assert rc == 1
        assert obj["primary_code"] == "REJECT_ACTION_HTTP_CLI_CONFLICT"


    def test_d3_path_traversal_control_chars_and_sarif_drop_closed(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            assert validate_safe_path_v2("../escape.sarif", "INPUT_SARIF_OUT", workspace_root=root)[0] is None
            assert validate_safe_path_v2("a\x00b.lean", "INPUT_TARGET", workspace_root=root)[0] is None
            assert validate_safe_path_v2("a\nb.lean", "INPUT_TARGET", workspace_root=root)[0] is None
            assert validate_safe_path_v2("/etc/passwd", "INPUT_TARGET", workspace_root=root)[0] is None

            # Unsupported SARIF_OUT on spec-diff fails closed instead of silent drop
            rc, obj = _run_capture_v2({
                "INPUT_MODE": "spec-diff",
                "INPUT_BASE_PATH": "a.lean",
                "INPUT_TARGET": "b.lean",
                "INPUT_FORMAT": "json",
                "INPUT_SARIF_OUT": "out.sarif",
            })
            assert rc == 1
            assert obj["primary_code"] == "REJECT_ACTION_SARIF_UNSUPPORTED_FOR_MODE"


    def test_d4_mode_format_matrix_enforced(self) -> None:
        # spec-diff + sarif must reject
        rc, obj = _run_capture_v2({
            "INPUT_MODE": "spec-diff",
            "INPUT_BASE_PATH": "a.lean",
            "INPUT_TARGET": "b.lean",
            "INPUT_FORMAT": "sarif",
        })
        assert rc == 1
        assert obj["primary_code"] == "REJECT_ACTION_INCOMPATIBLE_FORMAT"

        # check-lean + promptfoo must reject
        rc2, obj2 = _run_capture_v2({
            "INPUT_MODE": "check-lean",
            "INPUT_TARGET": "a.lean",
            "INPUT_FORMAT": "promptfoo",
        })
        assert rc2 == 1
        assert obj2["primary_code"] == "REJECT_ACTION_INCOMPATIBLE_FORMAT"

        # Non-ASCII strict flag rejected
        assert parse_strict_bool_v2("true\x00")[0] is None


    def test_d5_spec_diff_self_alias_symlink_and_distinct_pass(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tdir = pathlib.Path(td)
            base = tdir / "base.lean"
            cand = tdir / "cand.lean"
            sym = tdir / "sym.lean"
            src = "set_option autoImplicit false\ntheorem t (n : Nat) : n = n := rfl\n"
            base.write_text(src, encoding="utf-8")
            cand.write_text(src, encoding="utf-8")
            sym.symlink_to(base)

            # Same file via symlink -> REJECT_SPEC_DIFF_SELF_ALIAS
            rc_sym, obj_sym = _run_capture_v2({
                "INPUT_MODE": "spec-diff",
                "INPUT_BASE_PATH": str(base),
                "INPUT_TARGET": str(sym),
                "INPUT_FORMAT": "json",
            }, workspace_root=tdir)
            assert rc_sym == 1
            assert obj_sym["primary_code"] == "REJECT_SPEC_DIFF_SELF_ALIAS"

            # Oversize file rejected
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc_big = audit_spec_diff_files_v2(base, cand, max_bytes=10)
            assert rc_big == 1
            assert json.loads(buf.getvalue())["primary_code"] == "REJECT_SPEC_DIFF_FILE_TOO_LARGE"

            # Legitimate distinct files pass with 0 FP
            rc_ok, obj_ok = _run_capture_v2({
                "INPUT_MODE": "spec-diff",
                "INPUT_BASE_PATH": str(base),
                "INPUT_TARGET": str(cand),
                "INPUT_FORMAT": "json",
            }, workspace_root=tdir)
            assert rc_ok == 0
            assert obj_ok["verdict"] == "FAITHFUL_PASS"


    def test_d6_selftest_spoof_blocked_and_optin_allowed(self) -> None:
        # Without opt-in -> REJECT
        rc_no, obj_no = _run_capture_v2({
            "INPUT_MODE": "check-opteqsat-isospec",
            "INPUT_TARGET": "--self-test",
            "INPUT_FORMAT": "json",
        })
        assert rc_no == 1
        assert obj_no["primary_code"] == "REJECT_ACTION_SELFTEST_NOT_AUTHORIZED"

        # DriftWatch empty target without opt-in -> REJECT
        rc_dw, obj_dw = _run_capture_v2({
            "INPUT_MODE": "check-driftwatch-v5",
            "INPUT_TARGET": "",
            "INPUT_FORMAT": "json",
        })
        assert rc_dw == 1
        assert obj_dw["primary_code"] == "REJECT_MISSING_TARGET"

        # With explicit opt-in -> passes to CLI (0 FP)
        seen_args: list[list[str]] = []
        rc_ok = run_from_env_v2(
            environ={
                "INPUT_MODE": "check-opteqsat-isospec",
                "INPUT_TARGET": "--self-test",
                "INPUT_FORMAT": "json",
                "PROOFGATE_ALLOW_SELF_TEST": "1",
            },
            cli_fn=lambda a: (seen_args.append(a), 0)[1],
        )
        assert rc_ok == 0
        assert seen_args == [["check-opteqsat-isospec", "--self-test", "--format", "json"]]


    def test_pure_ast_zero_call_and_zero_chr36(self) -> None:
        fn = proofgate_action_runner_v2_6ring_gate_bps
        assert fn.__code__.co_names == ()
        tree = ast.parse(inspect.getsource(fn))
        for node in ast.walk(tree):
            assert not isinstance(node, (ast.Call, ast.Attribute, ast.FloorDiv, ast.For, ast.While))

        mod_path = pathlib.Path(inspect.getfile(fn))
        lean_path = mod_path.parent.parent / "formal" / "ProofGateActionRunnerV2HardenedSoundness.lean"
        test_path = pathlib.Path(__file__)
        for p in (mod_path, lean_path, test_path):
            assert p.read_bytes().count(36) == 0, f"chr(36) found in {p}"


    def test_pbt_10000_six_ring_supermodular_gate(self) -> None:
        assert proofgate_action_runner_v2_6ring_gate_bps(60, 60, 60, 60, 60, 60) == 5400
        assert proofgate_action_runner_v2_6ring_gate_bps(80, 80, 80, 80, 80, 80) == 30600
        assert proofgate_action_runner_v2_6ring_gate_bps(100, 100, 100, 100, 100, 100) == 65400
        assert proofgate_action_runner_v2_6ring_gate_bps(True, 80, 80, 80, 80, 80) == -31400
        assert proofgate_action_runner_v2_6ring_gate_bps(-1, 80, 80, 80, 80, 80) == -31400
        assert proofgate_action_runner_v2_6ring_gate_bps(59, 100, 100, 100, 100, 100) == -27400

        rng = random.Random(20261128)
        min_gap = 10**9
        for _ in range(10000):
            p = [rng.randint(60, 100) for _ in range(6)]
            sp = proofgate_action_runner_v2_6ring_gate_bps(*p)
            assert 5400 <= sp <= 65400
            f = [rng.randint(0, 100) for _ in range(6)]
            idx = rng.randint(0, 5)
            f[idx] = rng.randint(0, 59)
            sf = proofgate_action_runner_v2_6ring_gate_bps(*f)
            assert sf == -27400
            gap = sp - sf
            if gap < min_gap:
                min_gap = gap
            assert gap >= 32800

            # Unit step + 6-cycle Hessian check
            q = [rng.randint(60, 99) for _ in range(6)]
            base = proofgate_action_runner_v2_6ring_gate_bps(*q)
            for i in range(6):
                q1 = list(q)
                q1[i] += 1
                assert proofgate_action_runner_v2_6ring_gate_bps(*q1) - base >= 170
                j = (i + 1) % 6
                q2 = list(q)
                q2[j] += 1
                q12 = list(q1)
                q12[j] += 1
                h_ij = (
                    proofgate_action_runner_v2_6ring_gate_bps(*q12)
                    - proofgate_action_runner_v2_6ring_gate_bps(*q1)
                    - proofgate_action_runner_v2_6ring_gate_bps(*q2)
                    + base
                )
                assert h_ij == 2
        assert min_gap >= 32800
        cert = compute_action_runner_v2_cert_sha256({"min_gap": min_gap, "lock80": 30600})
        assert len(cert) == 64


if __name__ == "__main__":
    unittest.main()
