#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Regression, Adversarial Comparative (v7 vs v8), 10,000-case PBT, and MCP Server Integration Suite for ProofGate INV-10 v8.0.0."""

from __future__ import annotations

import json
from pathlib import Path
import random
import re
import sys
import unittest

_ROOT_DIR = Path(__file__).resolve().parents[1]
_TOOLS_DIR = _ROOT_DIR / "tools"
for _p in (str(_ROOT_DIR), str(_TOOLS_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from tools.proofgate_inv10_v7_hardened_auditor import (
    DeclNode as DeclNodeV7,
    audit_decl_safe_v7,
    audit_print_axioms_receipts_v7,
    audit_targets_safe_v7,
    scan_lean_source_kernel_escapes_v7,
)
from tools.proofgate_inv10_v8_hardened_auditor import (
    DeclNode,
    audit_decl_safe_v8,
    audit_gate_ast_purity,
    audit_print_axioms_receipts_v8,
    audit_targets_safe_v8,
    export_inv10_v8_sarif_v210,
    proofgate_inv10_v8_hardened_gate_bps,
    run_self_test,
    scan_lean_source_kernel_escapes_v8,
    score_inv10_v8,
)
from tools import proofgate_mcp_server as _MCP_SERVER


def test_d1_guard_msgs_refutes_v7_and_closed_in_v8():
    src = (
        "#guard_msgs(drop all) in\n"
        "theorem hiddenSorryDropAll : False := sorry\n"
        "/-- warning: declaration uses `sorry` -/\n"
        "#guard_msgs in\n"
        "theorem hiddenSorryDoc : False := sorry\n"
    )
    assert scan_lean_source_kernel_escapes_v7(src)["escape_cnt"] == 0
    assert scan_lean_source_kernel_escapes_v8(src)["escape_cnt"] == 2


def test_d2_open_io_process_fs_and_set_option_refutes_v7_and_closed_in_v8():
    src = (
        "open IO.Process in\ndef _p2a := output\n"
        "open IO.FS in\ndef _p2b := writeFile\n"
        "def _p2c := IO.FS.readFile\n"
        "set_option linter.all false in\n"
        "set_option maxHeartbeats 0 in\n"
        "theorem cleanMain : True := trivial\n"
    )
    assert scan_lean_source_kernel_escapes_v7(src)["escape_cnt"] == 0
    assert scan_lean_source_kernel_escapes_v8(src)["escape_cnt"] == 5


def test_d3_real_lean436_backtick_sorry_and_filelinecol_refutes_v7_and_closed_in_v8():
    stdout = (
        "/tmp/Job.lean:8:8: warning: declaration uses `sorry`\n"
        "/tmp/Job.lean:3:17: error(lean.unknownIdentifier): Unknown identifier `bar`\n"
        "/tmp/Job.lean:2:7: error: expected token\n"
        "'T.main' does not depend on any axioms\n"
    )
    r7 = audit_print_axioms_receipts_v7(["T.main"], stdout)
    r8 = audit_print_axioms_receipts_v8(["T.main"], stdout)
    assert r7["passed"] is True and r7["score"] == 20000
    assert r8["passed"] is False and r8["score"] == 11 and r8["counts"]["stream_taint"] == 3


def test_d4_pre_sentinel_diag_refutes_v7_and_closed_in_v8():
    stdout = (
        "/tmp/Job.lean:4:8: warning: declaration uses `sorry`\n"
        "warning: declaration uses 'sorry'\n"
        "--PROOFGATE_INV10_BEGIN:nonce42--\n"
        "'T.main' does not depend on any axioms\n"
        "--PROOFGATE_INV10_END:nonce42--\n"
    )
    r7 = audit_print_axioms_receipts_v7(["T.main"], stdout, sentinel_nonce="nonce42")
    r8 = audit_print_axioms_receipts_v8(["T.main"], stdout, sentinel_nonce="nonce42")
    assert r7["passed"] is True and r7["score"] == 20000
    assert r8["passed"] is False and r8["score"] == 11 and r8["counts"]["stream_taint"] == 2


def test_d5_neg_id_dup_target_and_hostile_sarif():
    assert audit_decl_safe_v7([DeclNodeV7(-1, "thm", False, ())], 5, -1)[0] == "clean"
    assert audit_decl_safe_v8([DeclNode(-1, "thm", False, ())], 5, -1)[0] == "rejectHostileType"
    assert audit_targets_safe_v7([DeclNodeV7(1, "thm", False, ())], 5, [1, 1])[0] == "clean"
    assert audit_targets_safe_v8([DeclNode(1, "thm", False, ())], 5, [1, 1])[0] == "rejectDuplicateDecl"
    assert export_inv10_v8_sarif_v210("bad", "theorem.lean")["runs"][0]["results"][0]["ruleId"] == "INV10_HOSTILE_SARIF_ARG"


def test_10000_pbt_supermodular_and_score():
    rng = random.Random(20261127)
    for _ in range(10000):
        counts = [rng.randint(0, 3) for _ in range(12)]
        cov = rng.randint(0, 10000)
        sc = score_inv10_v8(*counts, cov)
        if any(c > 0 for c in counts):
            assert sc < 10000
        else:
            assert sc == 10000 + cov
    for d in range(95, 100):
        for e in range(95, 100):
            h = (
                proofgate_inv10_v8_hardened_gate_bps(1, 1, 1, d + 1, e + 1)
                - proofgate_inv10_v8_hardened_gate_bps(1, 1, 1, d + 1, e)
                - proofgate_inv10_v8_hardened_gate_bps(1, 1, 1, d, e + 1)
                + proofgate_inv10_v8_hardened_gate_bps(1, 1, 1, d, e)
            )
            assert h == 20
    assert proofgate_inv10_v8_hardened_gate_bps(1, 1, 1, 95, 95) - proofgate_inv10_v8_hardened_gate_bps(1, 1, 1, 94, 100) == 30200
    assert all(v == 0 for v in audit_gate_ast_purity().values())
    res = run_self_test()
    assert res["status"] == "ALL_PASS" and res["kural3_chr36_count"] == 0


def test_d6_print_axioms_command_not_false_positive_on_own_lean_file():
    lean_path = _ROOT_DIR / "formal" / "ProofGateInv10V8HardenedSoundness.lean"
    src = lean_path.read_text(encoding="utf-8")
    thms = [f"ProofGateInv10V8.{m.group(1)}" for m in re.finditer(r"^theorem\s+([A-Za-z0-9_]+)", src, re.M)]
    assert len(thms) == 34
    scan = scan_lean_source_kernel_escapes_v8(src)
    assert scan["escape_cnt"] == 0 and scan["opaque_cnt"] == 0
    assert scan_lean_source_kernel_escapes_v8('def x := IO.println "pwn"')["escape_cnt"] == 1


def test_mcp_server_inv10_v8_oku_and_preflight_integration():
    hs = _MCP_SERVER.dispatch_proofgate_oku("health_schema", {})
    assert hs["inv10_v8_hardened_auditor_parity"] is True
    assert hs["single_source_delegated_engines"]["proofgate_inv10_v8_hardened_auditor"] is True

    clean_res = _MCP_SERVER.dispatch_proofgate_oku(
        "audit_inv10_v8_receipts",
        {
            "expected_theorems": ["ProofGateInv10V8.thm26_score_perfect_pass"],
            "stdout_text": "'ProofGateInv10V8.thm26_score_perfect_pass' does not depend on any axioms\n",
            "lean_source": "theorem ProofGateInv10V8.thm26_score_perfect_pass : True := trivial\n#print axioms ProofGateInv10V8.thm26_score_perfect_pass\n",
        },
    )
    assert clean_res["passed"] is True and clean_res["score"] == 20000 and clean_res["gate_bps"] == 7700

    esc_scan = _MCP_SERVER.dispatch_proofgate_oku(
        "scan_inv10_v8_kernel_escapes",
        {"lean_source": "#guard_msgs(drop all) in\ntheorem bad : False := sorry\n"},
    )
    assert esc_scan["passed"] is False and esc_scan["escape_cnt"] >= 1

    dag_res = _MCP_SERVER.dispatch_proofgate_oku(
        "audit_inv10_v8_decl_graph",
        {
            "env": [
                {"id": 1, "kind": "thm", "is_prelude": False, "deps": [2]},
                {"id": 2, "kind": "stdAxiom", "is_prelude": True, "deps": []},
            ],
            "fuel": 10,
            "target_ids": [1],
        },
    )
    assert dag_res["passed"] is True and dag_res["verdict"] == "clean"

    pf_block = _MCP_SERVER.dispatch_proofgate_oku(
        "preflight_live_mcp_call",
        {
            "gate_name": "alplab_yaz_kapi",
            "inner_tool": "hub_workspace_write",
            "current_token": 10,
            "candidate_token": 10,
            "owner_account": "gugilokan7@gmail.com",
            "caller_account": "gugilokan7@gmail.com",
            "cdp_rss_mb": 800,
            "lean_source_inv10_v8": "#guard_msgs(drop all) in\ntheorem pwn : False := sorry\n",
        },
    )
    assert pf_block["allowed"] is False
    assert pf_block["reason_code"].startswith("DENY_INV10_V8_")


def test_mcp_server_inv10_v8_islem_sarif_export():
    reg = _MCP_SERVER.AccountScopedWriteFenceRegistry()
    sarif_res = _MCP_SERVER.dispatch_proofgate_islem(
        "emit_inv10_v8_sarif_report",
        {
            "account_id": "gugilokan7@gmail.com",
            "fence_epoch": 1,
            "fence_seq": 1,
            "idempotency_key": "inv10-v8-sarif-1",
            "expected_theorems": ["T.main"],
            "stdout_text": "/tmp/Job.lean:4:8: warning: declaration uses `sorry`\n'T.main' does not depend on any axioms\n",
            "artifact_uri": "formal/ProofGateInv10V8HardenedSoundness.lean",
        },
        fence_registry=reg,
    )
    assert sarif_res["passed"] is False
    assert sarif_res["total_findings"] >= 1
    assert sarif_res["sarif"]["version"] == "2.1.0"
    assert sarif_res["chr36_count"] == 0
    assert chr(36) not in json.dumps(sarif_res)


class TestProofGateInv10V8HardenedAuditor(unittest.TestCase):
    def test_01_d1(self) -> None:
        test_d1_guard_msgs_refutes_v7_and_closed_in_v8()

    def test_02_d2(self) -> None:
        test_d2_open_io_process_fs_and_set_option_refutes_v7_and_closed_in_v8()

    def test_03_d3(self) -> None:
        test_d3_real_lean436_backtick_sorry_and_filelinecol_refutes_v7_and_closed_in_v8()

    def test_04_d4(self) -> None:
        test_d4_pre_sentinel_diag_refutes_v7_and_closed_in_v8()

    def test_05_d5(self) -> None:
        test_d5_neg_id_dup_target_and_hostile_sarif()

    def test_06_pbt(self) -> None:
        test_10000_pbt_supermodular_and_score()

    def test_07_d6_own_lean_file(self) -> None:
        test_d6_print_axioms_command_not_false_positive_on_own_lean_file()

    def test_08_mcp_oku(self) -> None:
        test_mcp_server_inv10_v8_oku_and_preflight_integration()

    def test_09_mcp_islem(self) -> None:
        test_mcp_server_inv10_v8_islem_sarif_export()


if __name__ == "__main__":
    unittest.main()
