"""Unittest & Pytest 1-to-1 parity suite for ProofGate DLQ Message Conservation AST Hook + pgv4-126..128 Auditor."""
from __future__ import annotations

import json
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from proofgate.proofgate_dlq_conservation_ast_hook import (
    ADVERSARIAL_TP_CASES,
    CLEAN_FP_CASES,
    OASIS_SARIF_DOC_URL,
    PYTHON_AST_DOC_URL,
    RULE_METADATA,
    audit_dlq_message_conservation_ast,
    build_sarif_210_report,
    check_dlq_conservation_equation,
    preflight_audit_submission,
    run_adversarial_benchmark,
)
from tools import proofgate_mcp_server as mcp_srv
from tools import proofgate_pgv4_126_128_ast_auditor as pgv4_auditor


class TestProofGateDlqConservationAstHook(unittest.TestCase):
    def test_benchmark_matrix_14_tp_0_fp(self) -> None:
        bench = run_adversarial_benchmark()
        self.assertEqual(bench["tp_hits"], 14)
        self.assertEqual(bench["tp_total"], 14)
        self.assertEqual(bench["fp_hits"], 0)
        self.assertEqual(bench["fp_total"], 6)
        self.assertTrue(bench["passed"])

    def test_chr36_in_source_fails_closed(self) -> None:
        bad_code = f"def pay():\n    return '100 {chr(36)}'\n"
        res = audit_dlq_message_conservation_ast(bad_code, filename="chr36.py")
        self.assertFalse(res["passed"])
        self.assertEqual(res["verdict"], "BLOCK")
        self.assertIn("DLQ-SYNTAX-OR-CHR36", res["rule_ids"])
        self.assertEqual(res["chr36_count"], 1)

    def test_non_string_source_fails_closed(self) -> None:
        res = audit_dlq_message_conservation_ast(None, filename="none.py")  # type: ignore[arg-type]
        self.assertFalse(res["passed"])
        self.assertIn("DLQ-SYNTAX-OR-CHR36", res["rule_ids"])

    def test_empty_valid_source_allowed(self) -> None:
        res = audit_dlq_message_conservation_ast("", filename="empty.py")
        self.assertTrue(res["passed"])
        self.assertEqual(res["verdict"], "ALLOW")
        self.assertEqual(res["violation_count"], 0)

    def test_syntax_error_reports_line_number(self) -> None:
        res = audit_dlq_message_conservation_ast("x = 1\ndef bad(:\n    pass\n", filename="syn.py")
        self.assertFalse(res["passed"])
        self.assertIn("DLQ-SYNTAX-OR-CHR36", res["rule_ids"])
        self.assertEqual(res["violations"][0]["line"], 2)

    def test_bool_annotated_assign_blocked(self) -> None:
        code = "def cfg():\n    max_retries: int = False\n    return max_retries\n"
        res = audit_dlq_message_conservation_ast(code)
        self.assertFalse(res["passed"])
        self.assertIn("DLQ-BOOL-AS-COUNT", res["rule_ids"])

    def test_bool_range_bound_blocked(self) -> None:
        code = "def loop():\n    for _ in range(True):\n        pass\n"
        res = audit_dlq_message_conservation_ast(code)
        self.assertFalse(res["passed"])
        self.assertIn("DLQ-BOOL-AS-COUNT", res["rule_ids"])

    def test_bool_keyword_retry_limit_blocked(self) -> None:
        code = "def submit(msg):\n    return retry_msg(msg, max_retries=True)\n"
        res = audit_dlq_message_conservation_ast(code)
        self.assertFalse(res["passed"])
        self.assertIn("DLQ-BOOL-AS-COUNT", res["rule_ids"])

    def test_bool_binop_counter_blocked(self) -> None:
        code = "def bump(retries):\n    return retries + True\n"
        res = audit_dlq_message_conservation_ast(code)
        self.assertFalse(res["passed"])
        self.assertIn("DLQ-BOOL-AS-COUNT", res["rule_ids"])

    def test_conservation_equation_valid(self) -> None:
        c = check_dlq_conservation_equation(10, 7, 2, 1, max_retries=3, retries=2)
        self.assertTrue(c["conserved"])
        self.assertEqual(c["dropped"], 0)
        self.assertTrue(c["retry_bounded"])
        self.assertEqual(c["errors"], [])

    def test_conservation_equation_detects_silent_drop(self) -> None:
        c = check_dlq_conservation_equation(10, 6, 1, 1, max_retries=3, retries=1)
        self.assertFalse(c["conserved"])
        self.assertEqual(c["dropped"], 2)
        self.assertTrue(any("DLQ-CONSERVATION-BREACH" in e for e in c["errors"]))

    def test_conservation_equation_detects_retry_overflow(self) -> None:
        c = check_dlq_conservation_equation(5, 3, 2, 0, max_retries=3, retries=4)
        self.assertTrue(c["conserved"])
        self.assertFalse(c["retry_bounded"])
        self.assertTrue(any("DLQ-UNBOUNDED-RETRY" in e for e in c["errors"]))

    def test_conservation_equation_rejects_bool_as_int(self) -> None:
        c = check_dlq_conservation_equation(1, True, 0, 0)
        self.assertFalse(c["conserved"])
        self.assertIsNone(c["dropped"])
        self.assertTrue(any("DLQ-BOOL-AS-COUNT" in e for e in c["errors"]))

    def test_conservation_equation_rejects_negative_counts(self) -> None:
        c = check_dlq_conservation_equation(5, 6, -1, 0)
        self.assertFalse(c["conserved"])
        self.assertTrue(any("DLQ-NEGATIVE-COUNT" in e for e in c["errors"]))

    def test_sarif_210_structure_and_urls(self) -> None:
        audit = audit_dlq_message_conservation_ast(ADVERSARIAL_TP_CASES[0]["code"], filename="consumer.py")
        rep = build_sarif_210_report(audit)
        sarif = rep["sarif"]
        self.assertEqual(sarif["version"], "2.1.0")
        self.assertEqual(len(sarif["runs"]), 1)
        driver = sarif["runs"][0]["tool"]["driver"]
        self.assertEqual(driver["informationUri"], OASIS_SARIF_DOC_URL)
        self.assertGreaterEqual(len(driver["rules"]), 1)
        loc = sarif["runs"][0]["results"][0]["locations"][0]["physicalLocation"]
        self.assertEqual(loc["artifactLocation"]["uri"], "consumer.py")
        self.assertGreaterEqual(loc["region"]["startLine"], 1)
        self.assertEqual(len(rep["sha256"]), 64)
        self.assertEqual(rep["chr36_count"], 0)

    def test_rule_metadata_covers_all_six_rules(self) -> None:
        expected = {
            "DLQ-SILENT-DROP-EXCEPT",
            "DLQ-ACK-BEFORE-PERSIST",
            "DLQ-UNBOUNDED-RETRY",
            "DLQ-BOOL-AS-COUNT",
            "DLQ-MISSING-DLQ-ROUTE",
            "DLQ-SYNTAX-OR-CHR36",
        }
        self.assertEqual(set(RULE_METADATA.keys()), expected)
        self.assertEqual(PYTHON_AST_DOC_URL, "https://docs.python.org/3/library/ast.html")
        self.assertEqual(OASIS_SARIF_DOC_URL, "https://docs.oasis-open.org/sarif/sarif/v2.1.0/os/sarif-v2.1.0-os.html")

    def test_preflight_with_conservation_counts_pass_and_fail(self) -> None:
        clean_code = CLEAN_FP_CASES[0]["code"]
        ok = preflight_audit_submission(
            clean_code,
            filename="ok.py",
            conservation_counts={"in_count": 5, "acked": 4, "dlq_enqueued": 1, "in_flight": 0, "max_retries": 3, "retries": 1},
        )
        self.assertTrue(ok["allowed"])
        bad = preflight_audit_submission(
            clean_code,
            filename="bad.py",
            conservation_counts={"in_count": 5, "acked": 3, "dlq_enqueued": 1, "in_flight": 0, "max_retries": 3, "retries": 1},
        )
        self.assertFalse(bad["allowed"])
        self.assertEqual(bad["verdict"], "BLOCK")

    def test_preflight_without_sarif_flag(self) -> None:
        res = preflight_audit_submission(CLEAN_FP_CASES[0]["code"], include_sarif=False)
        self.assertTrue(res["allowed"])
        self.assertIsNone(res["sarif_report"])
        self.assertEqual(len(res["sha256"]), 64)

    def test_mcp_server_health_schema_reports_dlq_hook(self) -> None:
        health = mcp_srv.dispatch_proofgate_oku("health_schema", {})
        self.assertTrue(health["dlq_conservation_ast_hook_parity"])
        self.assertTrue(health["single_source_delegated_engines"]["proofgate_dlq_conservation_ast_hook"])

    def test_mcp_server_tools_spec_exposes_dlq_and_preflight_ops(self) -> None:
        oku_enum = mcp_srv.MCP_TOOLS_SPEC[0]["inputSchema"]["properties"]["islem"]["enum"]
        self.assertIn("audit_dlq_message_conservation_ast", oku_enum)
        self.assertIn("preflight_audit_submission", oku_enum)

    def test_mcp_server_dispatch_audit_dlq_blocks_adversarial(self) -> None:
        res = mcp_srv.dispatch_proofgate_oku(
            "audit_dlq_message_conservation_ast",
            {"source_code": ADVERSARIAL_TP_CASES[3]["code"], "filename": "ack_early.py"},
        )
        self.assertFalse(res["passed"])
        self.assertIn("DLQ-ACK-BEFORE-PERSIST", res["rule_ids"])

    def test_mcp_server_dispatch_preflight_audit_submission_allows_clean(self) -> None:
        res = mcp_srv.dispatch_proofgate_oku(
            "preflight_audit_submission",
            {"source_code": CLEAN_FP_CASES[1]["code"], "filename": "bounded.py", "include_sarif": True},
        )
        self.assertTrue(res["allowed"])
        self.assertEqual(res["verdict"], "ALLOW")
        self.assertEqual(res["sarif_report"]["sarif_version"], "2.1.0")

    def test_mcp_server_jsonrpc_preflight_audit_submission(self) -> None:
        msg = {
            "jsonrpc": "2.0",
            "id": 42,
            "method": "tools/call",
            "params": {
                "name": "proofgate_oku",
                "arguments": {
                    "islem": "preflight_audit_submission",
                    "parametreler_json": json.dumps(
                        {"source_code": ADVERSARIAL_TP_CASES[0]["code"], "filename": "rpc_drop.py"}
                    ),
                },
            },
        }
        resp = mcp_srv.handle_jsonrpc_message(msg)
        self.assertIn("result", resp)
        payload = json.loads(resp["result"]["content"][0]["text"])
        self.assertFalse(payload["allowed"])
        self.assertIn("DLQ-SILENT-DROP-EXCEPT", payload["audit"]["rule_ids"])

    def test_pgv4_126_128_ast_auditor_dlq_conservation_self_check(self) -> None:
        chk = pgv4_auditor.run_ast_conservation_self_check(ROOT)
        self.assertTrue(chk["passed"])
        self.assertTrue(chk["all_traps_caught"])
        self.assertEqual(chk["total_traps"], 10)
        self.assertEqual(chk["formal_theorems_parsed"], 18)
        self.assertEqual(chk["formal_dlq_partition"]["accepted_count"], 18)
        self.assertEqual(chk["formal_dlq_partition"]["dlq_count"], 0)

    def test_zero_chr36_in_all_deliverable_python_files(self) -> None:
        for rel in (
            "proofgate/proofgate_dlq_conservation_ast_hook.py",
            "tests/test_proofgate_dlq_conservation_ast_hook.py",
            "tools/proofgate_mcp_server.py",
            "tools/proofgate_pgv4_126_128_ast_auditor.py",
            "formal/ProofGateMessageConservation.lean",
            "formal/ProofGateDlqConservationAstSoundness.lean",
        ):
            content = (ROOT / rel).read_text(encoding="utf-8")
            self.assertNotIn(chr(36), content, f"chr(36) found in {rel}")


def _attach_parametrized_methods() -> None:
    for case in ADVERSARIAL_TP_CASES:
        cid = case["id"].replace("-", "_")

        def _make_tp(c: dict[str, str]):
            def _test(self: TestProofGateDlqConservationAstHook) -> None:
                res = preflight_audit_submission(c["code"], filename=f"{c['id']}.py")
                self.assertFalse(res["allowed"])
                self.assertEqual(res["verdict"], "BLOCK")
                self.assertIn(c["expected_rule"], res["audit"]["rule_ids"])
                self.assertEqual(res["sarif_report"]["sarif_version"], "2.1.0")
                self.assertGreaterEqual(res["sarif_report"]["total_findings"], 1)
                self.assertEqual(res["sarif_report"]["chr36_count"], 0)

            return _test

        setattr(TestProofGateDlqConservationAstHook, f"test_tp_{cid}", _make_tp(case))

    for case in CLEAN_FP_CASES:
        cid = case["id"].replace("-", "_")

        def _make_fp(c: dict[str, str]):
            def _test(self: TestProofGateDlqConservationAstHook) -> None:
                res = preflight_audit_submission(c["code"], filename=f"{c['id']}.py")
                self.assertTrue(res["allowed"])
                self.assertEqual(res["verdict"], "ALLOW")
                self.assertEqual(res["audit"]["violation_count"], 0)
                self.assertEqual(res["sarif_report"]["total_findings"], 0)
                self.assertEqual(res["chr36_count"], 0)

            return _test

        setattr(TestProofGateDlqConservationAstHook, f"test_fp_{cid}", _make_fp(case))


_attach_parametrized_methods()


if __name__ == "__main__":
    unittest.main()
