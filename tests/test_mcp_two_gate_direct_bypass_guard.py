"""Unit tests for ProofGate 2-gate direct read/exec call-path blocker & chr(36) == 0 invariant (eylem #708 / EYLEM-708-11301151)."""
from __future__ import annotations

import importlib.util
import io
import json
import pathlib
import re
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from types import ModuleType
from typing import Any, Dict

from proofgate.ast_gate import check_python_cloak_ast_v2, check_python_source
from proofgate.mcp_two_gate_direct_bypass_guard import (
    ALL_CANONICAL_INNER_TOOLS,
    CANONICAL_READ_TOOLS,
    CANONICAL_TWO_GATES,
    CANONICAL_WRITE_TOOLS,
    HOST_GATEWAY_EXEC_TOOLS,
    LEGACY_SINGLE_GATE_TOOLS,
    RULE_AST_DIRECT_CALL_BYPASS,
    RULE_CHR36_INVARIANT,
    RULE_DIRECT_TOOL_BYPASS,
    RULE_GATE_POLARITY_OR_ALIAS,
    RULE_HOST_GATEWAY_BYPASS,
    RULE_LEGACY_SINGLE_GATE,
    RULE_TRACE_DIRECT_CALL_BYPASS,
    assert_chr36_zero_invariant,
    audit_mcp_call_trace,
    audit_python_mcp_two_gate,
    build_adversarial_two_gate_demo_source,
    canonicalize_mcp_tool_name,
    count_chr36_in_bytes,
    count_chr36_in_text,
    enforce_zero_chr36_egress,
    evaluate_two_gate_call_path,
    export_two_gate_sarif_v210,
    is_host_gateway_or_exec_tool,
    main as two_gate_cli_main,
    replay_two_gate_audit_rows,
    run_two_gate_self_test,
    sanitize_two_gate_sarif_uri,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


def _load_proofgate_mcp_server_module() -> ModuleType:
    target = REPO_ROOT / "tools" / "proofgate_mcp_server.py"
    spec = importlib.util.spec_from_file_location("proofgate_mcp_server_eylem708", target)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Unable to load {target}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod


class TestMcpTwoGateDirectBypassGuard(unittest.TestCase):
    """Comprehensive unit tests for eylem #708: 2-gate call-path enforcement and chr(36) == 0 invariant."""

    def setUp(self) -> None:
        # Runtime construction of ASCII codepoint 36 without embedding byte 36 in repository source
        self.sym36 = bytes([36]).decode("ascii")
        self.assertEqual(ord(self.sym36), 36)

    def test_01_canonical_two_gate_catalog_disjointness_and_completeness(self) -> None:
        self.assertEqual(CANONICAL_TWO_GATES, frozenset({"alplab_oku", "alplab_islem"}))
        self.assertEqual(len(CANONICAL_READ_TOOLS), 53)
        self.assertEqual(len(CANONICAL_WRITE_TOOLS), 39)
        self.assertEqual(CANONICAL_READ_TOOLS & CANONICAL_WRITE_TOOLS, frozenset())
        self.assertEqual(ALL_CANONICAL_INNER_TOOLS & HOST_GATEWAY_EXEC_TOOLS, frozenset())
        self.assertEqual(ALL_CANONICAL_INNER_TOOLS & LEGACY_SINGLE_GATE_TOOLS, frozenset())
        for must_read in ("hafiza_sor", "postgres_sql", "dosya_oku", "hub_veri_cek", "hub_oeis_ara", "hub_anlamsal_ara"):
            self.assertIn(must_read, CANONICAL_READ_TOOLS)
        for must_write in ("hesap_tur_teslim_et", "hub_sandbox_python", "hub_sandbox_lean", "hub_github_publish", "ajan_uyandir"):
            self.assertIn(must_write, CANONICAL_WRITE_TOOLS)

    def test_02_canonical_alplab_oku_and_alplab_islem_allowed(self) -> None:
        dec_read = evaluate_two_gate_call_path(
            "alplab_oku",
            "postgres_sql",
            raw_json_payload='{"sql": "SELECT 1"}',
            allow_kapi_aliases=False,
        )
        self.assertTrue(dec_read.allowed)
        self.assertEqual(dec_read.verdict, "ACCEPT")
        self.assertEqual(dec_read.reason_code, "ALLOW_READ_GATE")
        self.assertEqual(dec_read.chr36_count, 0)
        self.assertTrue(dec_read.chr36_invariant_ok)

        dec_write = evaluate_two_gate_call_path(
            "alplab_islem",
            "hesap_tur_teslim_et",
            raw_json_payload='{"paket_kodu": "EYLEM-708-11301151", "ozet": "0.0000 USD"}',
            allow_kapi_aliases=False,
        )
        self.assertTrue(dec_write.allowed)
        self.assertEqual(dec_write.verdict, "ACCEPT")
        self.assertEqual(dec_write.reason_code, "ALLOW_WRITE_GATE")
        self.assertEqual(dec_write.chr36_count, 0)
        self.assertTrue(dec_write.chr36_invariant_ok)

    def test_03_direct_read_tool_call_paths_blocked_even_with_empty_inner_tool(self) -> None:
        for direct_read in (
            "postgres_sql",
            "hafiza_sor",
            "dosya_oku",
            "hub_workspace_read",
            "hub_workspace_list",
            "hub_veri_cek",
            "hub_oeis_ara",
            "hub_anlamsal_ara",
            "notion_ara",
            "notion_sayfa_oku",
        ):
            for inner_val in ("", direct_read, "hafiza_sor"):
                dec = evaluate_two_gate_call_path(direct_read, inner_val, allow_kapi_aliases=True)
                self.assertFalse(dec.allowed, f"{direct_read} ({inner_val!r}) must be blocked")
                self.assertEqual(dec.rule_id, RULE_DIRECT_TOOL_BYPASS)
                self.assertEqual(dec.reason_code, "DENY_DIRECT_TOOL_BYPASS")
                self.assertEqual(dec.advisory, "ROUTE_VIA_ALPLAB_OKU")

    def test_04_direct_exec_and_write_tool_call_paths_blocked(self) -> None:
        for direct_exec in (
            "hub_sandbox_python",
            "hub_sandbox_lean",
            "hub_workspace_write",
            "hub_github_publish",
            "hub_github_checkout",
            "hesap_tur_teslim_et",
            "gorev_al",
            "gorev_teslim",
            "agy_komut_gonder",
            "noronik_hafiza_yaz",
        ):
            for inner_val in ("", direct_exec):
                dec = evaluate_two_gate_call_path(direct_exec, inner_val, allow_kapi_aliases=True)
                self.assertFalse(dec.allowed, f"{direct_exec} ({inner_val!r}) must be blocked")
                self.assertEqual(dec.rule_id, RULE_DIRECT_TOOL_BYPASS)
                self.assertEqual(dec.reason_code, "DENY_DIRECT_TOOL_BYPASS")
                self.assertEqual(dec.advisory, "ROUTE_VIA_ALPLAB_ISLEM")

    def test_05_namespace_prefixed_and_homoglyph_spoofed_calls_blocked(self) -> None:
        pref_read = evaluate_two_gate_call_path(
            "custom_mcp__39b7d7746a3bd14500066076fb7ac6600227b88e40229295:postgres_sql",
            "",
            allow_kapi_aliases=True,
        )
        self.assertFalse(pref_read.allowed)
        self.assertEqual(pref_read.reason_code, "DENY_DIRECT_TOOL_BYPASS")

        pref_exec = evaluate_two_gate_call_path(
            "mcp__alplab_bulut__hub_sandbox_python",
            "hub_sandbox_python",
            allow_kapi_aliases=True,
        )
        self.assertFalse(pref_exec.allowed)
        self.assertEqual(pref_exec.reason_code, "DENY_DIRECT_TOOL_BYPASS")

        pref_strict_gate = evaluate_two_gate_call_path(
            "custom_mcp__39b7d7:alplab_oku",
            "hafiza_sor",
            allow_kapi_aliases=False,
        )
        self.assertFalse(pref_strict_gate.allowed)
        self.assertEqual(pref_strict_gate.reason_code, "DENY_NON_CANONICAL_OUTER_GATE")

        for spoof_gate in ("\u0430lplab_oku", "alplab\u200b_oku", "alplab_\u0456slem"):
            spoof_dec = evaluate_two_gate_call_path(spoof_gate, "hafiza_sor", allow_kapi_aliases=True)
            self.assertFalse(spoof_dec.allowed)
            self.assertEqual(spoof_dec.reason_code, "DENY_NAMESPACE_OR_HOMOGLYPH_BYPASS")

    def test_06_legacy_alplab_tek_kapi_blocked_everywhere(self) -> None:
        d_outer = evaluate_two_gate_call_path("alplab_tek_kapi", "hub_workspace_read", allow_kapi_aliases=True)
        d_inner = evaluate_two_gate_call_path("alplab_islem", "alplab_tek_kapi", allow_kapi_aliases=True)
        d_nested = evaluate_two_gate_call_path(
            "alplab_islem",
            "hesap_tur_teslim_et",
            raw_json_payload='{"nested_tool": "alplab_tek_kapi"}',
            allow_kapi_aliases=True,
        )
        for d in (d_outer, d_inner, d_nested):
            self.assertFalse(d.allowed)
            self.assertEqual(d.rule_id, RULE_LEGACY_SINGLE_GATE)
            self.assertEqual(d.reason_code, "DENY_LEGACY_SINGLE_GATE_BYPASS")

    def test_07_host_gateway_and_dc_shell_smuggling_blocked(self) -> None:
        for gw_tool in (
            "gateway_arac_cagir",
            "gateway_araclari_listele",
            "dc_shell",
            "dc_write_file",
            "dc_read_file",
            "dc_list_dir",
            "chrome_navigate",
            "playwright_evaluate",
            "context7_get_library_docs",
        ):
            self.assertTrue(is_host_gateway_or_exec_tool(gw_tool))
            d_top = evaluate_two_gate_call_path(gw_tool, "", allow_kapi_aliases=True)
            d_read = evaluate_two_gate_call_path("alplab_oku", gw_tool, allow_kapi_aliases=True)
            d_write = evaluate_two_gate_call_path("alplab_islem", gw_tool, allow_kapi_aliases=True, allow_gateway_exec=False)
            for d in (d_top, d_read, d_write):
                self.assertFalse(d.allowed, gw_tool)
                self.assertEqual(d.rule_id, RULE_HOST_GATEWAY_BYPASS)
                self.assertEqual(d.reason_code, "DENY_DIRECT_HOST_EXEC_OR_GATEWAY_BYPASS")

        d_read_override = evaluate_two_gate_call_path(
            "alplab_oku",
            "dc_shell",
            allow_kapi_aliases=True,
            allow_gateway_exec=True,
        )
        self.assertFalse(d_read_override.allowed)
        self.assertEqual(d_read_override.reason_code, "DENY_DIRECT_HOST_EXEC_OR_GATEWAY_BYPASS")

        d_nested_gw = evaluate_two_gate_call_path(
            "alplab_islem",
            "hub_task_submit",
            raw_json_payload='{"params_json": "{\\"arac_adi\\": \\"dc_shell\\"}"}',
            allow_kapi_aliases=True,
        )
        self.assertFalse(d_nested_gw.allowed)
        self.assertEqual(d_nested_gw.reason_code, "DENY_DIRECT_HOST_EXEC_OR_GATEWAY_BYPASS")

    def test_08_strict_outer_gate_polarity_and_recursive_self_gate_rules(self) -> None:
        d_alias_strict = evaluate_two_gate_call_path("alplab_oku_kapi", "hafiza_sor", allow_kapi_aliases=False)
        self.assertFalse(d_alias_strict.allowed)
        self.assertEqual(d_alias_strict.reason_code, "DENY_NON_CANONICAL_OUTER_GATE")

        d_alias_perm = evaluate_two_gate_call_path("alplab_oku_kapi", "hafiza_sor", allow_kapi_aliases=True)
        self.assertTrue(d_alias_perm.allowed)

        d_w_on_r = evaluate_two_gate_call_path("alplab_oku", "hub_workspace_write")
        self.assertFalse(d_w_on_r.allowed)
        self.assertEqual(d_w_on_r.reason_code, "DENY_WRITE_ON_READ_GATE")

        d_r_on_w = evaluate_two_gate_call_path("alplab_islem", "postgres_sql")
        self.assertFalse(d_r_on_w.allowed)
        self.assertEqual(d_r_on_w.reason_code, "DENY_READ_OR_UNKNOWN_ON_WRITE_GATE")

        for g1 in ("alplab_oku", "alplab_islem"):
            d_emp = evaluate_two_gate_call_path(g1, "")
            self.assertFalse(d_emp.allowed)
            self.assertEqual(d_emp.reason_code, "DENY_EMPTY_INNER_TOOL")
            for g2 in ("alplab_oku", "alplab_islem", "alplab_oku_kapi", "alplab_yaz_kapi"):
                d_rec = evaluate_two_gate_call_path(g1, g2, allow_kapi_aliases=True)
                self.assertFalse(d_rec.allowed)
                self.assertEqual(d_rec.reason_code, "DENY_RECURSIVE_SELF_GATE")

    def test_09_chr36_zero_invariant_on_call_path_inputs_and_outputs(self) -> None:
        bad_gate = evaluate_two_gate_call_path("alplab_oku" + self.sym36, "hafiza_sor")
        bad_inner = evaluate_two_gate_call_path("alplab_oku", "hafiza_sor" + self.sym36)
        bad_payload = evaluate_two_gate_call_path(
            "alplab_islem",
            "hesap_tur_teslim_et",
            raw_json_payload='{"ozet": "cost 15 ' + self.sym36 + '"}',
        )
        bad_extra = evaluate_two_gate_call_path(
            "alplab_oku",
            "hafiza_sor",
            extra_text_fields=("clean", "price=" + self.sym36 + "5"),
        )
        for dec in (bad_gate, bad_inner, bad_payload, bad_extra):
            self.assertFalse(dec.allowed)
            self.assertEqual(dec.rule_id, RULE_CHR36_INVARIANT)
            self.assertEqual(dec.reason_code, "DENY_KURAL3_CHR36_INVARIANT")
            self.assertGreaterEqual(dec.chr36_count, 1)
            self.assertFalse(dec.chr36_invariant_ok)
            serialized = assert_chr36_zero_invariant(dec.to_dict())
            self.assertEqual(count_chr36_in_bytes(serialized), 0)

    def test_10_chr36_zero_invariant_ast_literals_escapes_and_constructors(self) -> None:
        raw_src = "def f():\n    return '10 " + self.sym36 + "'\n"
        r_raw = audit_python_mcp_two_gate(raw_src)
        self.assertEqual(r_raw.verdict, "REJECT")
        self.assertFalse(r_raw.chr36_invariant_ok)
        self.assertIn("DENY_KURAL3_CHR36_INVARIANT", r_raw.violations)
        self.assertEqual(count_chr36_in_bytes(assert_chr36_zero_invariant(r_raw.to_dict())), 0)

        esc_src = 'def f():\n    s = "\\x24"\n    return s\n'
        self.assertEqual(count_chr36_in_text(esc_src), 0)
        r_esc = audit_python_mcp_two_gate(esc_src)
        self.assertEqual(r_esc.verdict, "REJECT")
        self.assertFalse(r_esc.chr36_invariant_ok)
        self.assertIn("DENY_KURAL3_CHR36_ESCAPE_LITERAL", r_esc.violations)

        chr_src = "def f():\n    k = 30\n    return chr(k + 6)\n"
        self.assertEqual(count_chr36_in_text(chr_src), 0)
        r_chr = audit_python_mcp_two_gate(chr_src)
        self.assertEqual(r_chr.verdict, "REJECT")
        self.assertFalse(r_chr.chr36_invariant_ok)
        self.assertIn("DENY_KURAL3_CHR36_CONSTRUCTOR", r_chr.violations)

        bytes_src = "def f():\n    return bytes([36])\n"
        r_bytes = audit_python_mcp_two_gate(bytes_src)
        self.assertEqual(r_bytes.verdict, "REJECT")
        self.assertFalse(r_bytes.chr36_invariant_ok)
        self.assertIn("DENY_KURAL3_CHR36_BYTES_CONSTRUCTOR", r_bytes.violations)

        ok_chr65 = (
            "def f():\n"
            "    c = chr(65)\n"
            "    return alplab_oku(islem='yardim', parametreler_json='{}')\n"
        )
        r_ok65 = audit_python_mcp_two_gate(ok_chr65)
        self.assertEqual(r_ok65.verdict, "ACCEPT")
        self.assertTrue(r_ok65.chr36_invariant_ok)
        self.assertEqual(r_ok65.chr36_count, 0)

    def test_11_static_python_ast_direct_bypass_and_alias_detection(self) -> None:
        clean_code = (
            "def workflow():\n"
            "    q = alplab_oku(islem='hafiza_sor', parametreler_json='{\"sorgu\": \"eylem 708\"}')\n"
            "    w = alplab_islem(islem='hesap_tur_teslim_et', parametreler_json='{\"ozet\": \"0.0000 USD\"}')\n"
            "    return (q, w)\n"
        )
        rep_ok = audit_python_mcp_two_gate(clean_code)
        self.assertEqual(rep_ok.verdict, "ACCEPT")
        self.assertEqual(rep_ok.allowed_calls, 2)
        self.assertEqual(rep_ok.blocked_calls, 0)
        self.assertEqual(len(rep_ok.rfc6962_merkle_root), 64)

        adv_rep = audit_python_mcp_two_gate(build_adversarial_two_gate_demo_source())
        self.assertEqual(adv_rep.verdict, "REJECT")
        self.assertEqual(adv_rep.blocked_calls, 6)
        for expected_code in (
            "DENY_DIRECT_TOOL_BYPASS",
            "DENY_LEGACY_SINGLE_GATE_BYPASS",
            "DENY_DIRECT_HOST_EXEC_OR_GATEWAY_BYPASS",
            "DENY_WRITE_ON_READ_GATE",
            "DENY_KURAL3_CHR36_CONSTRUCTOR",
        ):
            self.assertIn(expected_code, adv_rep.violations)

    def test_12_static_python_ast_getattr_host_imports_and_dynamic_inner_tool(self) -> None:
        bypass_code = (
            "import subprocess\n"
            "def sneaky(client, dyn_tool):\n"
            "    f = getattr(client, 'postgres_sql')\n"
            "    a = f(sql='SELECT 1')\n"
            "    b = alplab_oku(islem=dyn_tool)\n"
            "    c = open('secret.txt')\n"
            "    return (a, b, c)\n"
        )
        rep = audit_python_mcp_two_gate(bypass_code)
        self.assertEqual(rep.verdict, "REJECT")
        self.assertIn("REJECT_AST_DIRECT_HOST_IMPORT_BYPASS", rep.violations)
        self.assertIn("DENY_DIRECT_TOOL_BYPASS", rep.violations)
        self.assertIn("DENY_DYNAMIC_UNANALYZABLE_INNER_TOOL", rep.violations)
        self.assertIn("REJECT_AST_DIRECT_HOST_CALL_BYPASS", rep.violations)

    def test_13_jsonrpc_markdown_and_jsonl_trace_auditor(self) -> None:
        md_clean = (
            "Turn trace:\n"
            "```json\n"
            '{"arac": "alplab_oku", "params": {"arac": "hafiza_sor", "sorgu": "proofgate"}}\n'
            "```\n"
            "```json\n"
            '{"arac": "alplab_islem", "params": {"arac": "hesap_tur_teslim_et", "ozet": "0.00 USD"}}\n'
            "```\n"
        )
        r_md_ok = audit_mcp_call_trace(md_clean)
        self.assertEqual(r_md_ok.verdict, "ACCEPT")
        self.assertEqual(r_md_ok.allowed_calls, 2)
        self.assertEqual(r_md_ok.blocked_calls, 0)

        jsonrpc_bad = [
            {
                "jsonrpc": "2.0",
                "id": 1,
                "method": "tools/call",
                "params": {"name": "hub_sandbox_python", "arguments": {"job_id": "j1", "code": "x=1"}},
            },
            {
                "jsonrpc": "2.0",
                "id": 2,
                "method": "tools/call",
                "params": {"name": "alplab_oku", "arguments": {"islem": "dc_shell", "parametreler_json": "{}"}},
            },
        ]
        r_rpc_bad = audit_mcp_call_trace(jsonrpc_bad)
        self.assertEqual(r_rpc_bad.verdict, "REJECT")
        self.assertEqual(r_rpc_bad.blocked_calls, 2)
        self.assertIn("DENY_DIRECT_TOOL_BYPASS", r_rpc_bad.violations)
        self.assertIn("DENY_DIRECT_HOST_EXEC_OR_GATEWAY_BYPASS", r_rpc_bad.violations)

        dup_json = '{"arac": "postgres_sql", "arac": "alplab_oku", "islem": "hafiza_sor"}'
        r_dup = audit_mcp_call_trace(dup_json)
        self.assertEqual(r_dup.verdict, "REJECT")
        self.assertIn("DENY_MALFORMED_JSON_PAYLOAD", r_dup.violations)

    def test_14_live_72h_pg17_audit_telemetry_replay(self) -> None:
        sample_72h_rows = [
            {"dis_kapi": "alplab_oku_kapi", "ic_arac": "postgres_sql", "cnt": 2400},
            {"dis_kapi": "alplab_yaz_kapi", "ic_arac": "hesap_tur_teslim_et", "cnt": 310},
            {"dis_kapi": "alplab_oku_kapi", "ic_arac": "dc_shell", "cnt": 1707},
            {"dis_kapi": "alplab_yaz_kapi", "ic_arac": "dc_shell", "cnt": 11202},
            {"dis_kapi": "alplab_tek_kapi", "ic_arac": "dc_shell", "cnt": 16},
            {"dis_kapi": "alplab_tek_kapi", "ic_arac": "hub_workspace_read", "cnt": 15},
            {"dis_kapi": "hub_sandbox_lean", "ic_arac": "hub_sandbox_lean", "cnt": 977},
            {"dis_kapi": "hub_veri_cek", "ic_arac": "hub_veri_cek", "cnt": 930},
            {"dis_kapi": "postgres_sql", "ic_arac": "postgres_sql", "cnt": 698},
            {"dis_kapi": "alplab_yaz_kapi", "ic_arac": "alplab_yaz_kapi", "cnt": 156},
        ]
        rep = replay_two_gate_audit_rows(sample_72h_rows, allow_kapi_aliases=True)
        self.assertEqual(rep["allowed_calls"], 2400 + 310)
        self.assertEqual(rep["blocked_calls"], 1707 + 11202 + 16 + 15 + 977 + 930 + 698 + 156)
        self.assertEqual(rep["blocked_by_reason"]["DENY_DIRECT_HOST_EXEC_OR_GATEWAY_BYPASS"], 1707 + 11202)
        self.assertEqual(rep["blocked_by_reason"]["DENY_LEGACY_SINGLE_GATE_BYPASS"], 31)
        self.assertEqual(rep["blocked_by_reason"]["DENY_DIRECT_TOOL_BYPASS"], 977 + 930 + 698)
        self.assertEqual(rep["blocked_by_reason"]["DENY_RECURSIVE_SELF_GATE"], 156)
        self.assertEqual(rep["chr36_count"], 0)

    def test_15_strict_oasis_sarif_v210_export_and_chr36_scrubbing(self) -> None:
        noisy_report: Dict[str, Any] = {
            "verdict": "REJECT",
            "rfc6962_merkle_root": "a" * 64,
            "findings": [
                {
                    "rule_id": RULE_CHR36_INVARIANT,
                    "code": "DENY_KURAL3_CHR36_INVARIANT",
                    "message": "Found symbol " + self.sym36 + "100 in payload",
                    "line": 4,
                    "column": 2,
                    "uri": "../etc/passwd" + self.sym36,
                }
            ],
        }
        sarif = export_two_gate_sarif_v210(noisy_report, artifact_uri="tests/sample.py")
        self.assertEqual(set(sarif.keys()), {"version", "runs"})
        self.assertEqual(sarif["version"], "2.1.0")
        raw_bytes = assert_chr36_zero_invariant(sarif)
        self.assertEqual(count_chr36_in_bytes(raw_bytes), 0)
        loc_uri = sarif["runs"][0]["results"][0]["locations"][0]["physicalLocation"]["artifactLocation"]["uri"]
        self.assertEqual(loc_uri, "sanitized_mcp_target.py")
        self.assertEqual(sanitize_two_gate_sarif_uri("./proofgate/mcp_two_gate_direct_bypass_guard.py"), "proofgate/mcp_two_gate_direct_bypass_guard.py")

    def test_16_cli_entrypoint_selftest_adversarial_and_sarif_file(self) -> None:
        buf_st = io.StringIO()
        with redirect_stdout(buf_st):
            rc_st = two_gate_cli_main(["--self-test"])
        self.assertEqual(rc_st, 0)
        st_obj = json.loads(buf_st.getvalue())
        self.assertEqual(st_obj["verdict"], "ACCEPT")
        self.assertEqual(count_chr36_in_text(buf_st.getvalue()), 0)

        with tempfile.TemporaryDirectory() as tmpdir:
            sarif_p = pathlib.Path(tmpdir) / "adv.sarif.json"
            buf_adv = io.StringIO()
            with redirect_stdout(buf_adv):
                rc_adv = two_gate_cli_main(["--adversarial-demo", "--sarif-out", str(sarif_p)])
            self.assertEqual(rc_adv, 1)
            self.assertTrue(sarif_p.is_file())
            self.assertEqual(sarif_p.read_bytes().count(36), 0)
            sarif_loaded = json.loads(sarif_p.read_text(encoding="utf-8"))
            self.assertEqual(len(sarif_loaded["runs"][0]["results"]), 6)

    def test_17_ast_gate_integration_and_mcp_server_gap_closure(self) -> None:
        clean_agent_py = (
            "def run_agent(q):\n"
            "    a = alplab_oku(islem='hafiza_sor', parametreler_json=q)\n"
            "    b = alplab_islem(islem='hesap_tur_teslim_et', parametreler_json='{\"ozet\": \"0.0000 USD\"}')\n"
            "    return (a, b)\n"
        )
        res_ok = check_python_source(clean_agent_py, check_mcp_two_gate=True)
        self.assertEqual(res_ok.verdict, "ACCEPT")
        self.assertEqual(res_ok.violations, [])

        direct_bypass_py = (
            "def bad_agent(q):\n"
            "    a = postgres_sql(sql=q)\n"
            "    b = hub_sandbox_python(job_id='j1', code='x=1')\n"
            "    c = 'cost 5 ' + chr(36)\n"
            "    return (a, b, c)\n"
        )
        res_legacy = check_python_source(direct_bypass_py, check_mcp_two_gate=False)
        self.assertEqual(res_legacy.verdict, "ACCEPT")

        res_guarded = check_python_source(direct_bypass_py, check_mcp_two_gate=True)
        self.assertEqual(res_guarded.verdict, "REJECT")
        self.assertIn("DENY_DIRECT_TOOL_BYPASS", res_guarded.violations)
        self.assertIn("DENY_KURAL3_CHR36_CONSTRUCTOR", res_guarded.violations)
        self.assertEqual(count_chr36_in_bytes(json.dumps(res_guarded.to_dict()).encode("utf-8")), 0)

        w_dict = check_python_cloak_ast_v2(direct_bypass_py, check_mcp_two_gate=True)
        self.assertEqual(w_dict["verdict"], "REJECT")
        self.assertEqual(count_chr36_in_bytes(json.dumps(w_dict).encode("utf-8")), 0)

        srv = _load_proofgate_mcp_server_module()
        st = srv.run_self_test()
        self.assertEqual(st["self_test"], "PASS")
        self.assertEqual(count_chr36_in_bytes(json.dumps(st).encode("utf-8")), 0)

        for bad_call, exp_reason in (
            (("hub_veri_cek", ""), "DENY_DIRECT_TOOL_BYPASS"),
            (("custom_mcp__39b7d7:hub_sandbox_lean", ""), "DENY_DIRECT_TOOL_BYPASS"),
            (("alplab_tek_kapi", "hub_workspace_read"), "DENY_LEGACY_SINGLE_GATE_BYPASS"),
            (("alplab_oku_kapi", "dc_shell"), "DENY_DIRECT_HOST_EXEC_OR_GATEWAY_BYPASS"),
        ):
            dec = evaluate_two_gate_call_path(bad_call[0], bad_call[1], allow_kapi_aliases=True)
            self.assertFalse(dec.allowed)
            self.assertEqual(dec.reason_code, exp_reason)

    def test_18_repository_artifacts_and_lean_proof_preserve_chr36_zero_invariant(self) -> None:
        checked_rel_paths = [
            "proofgate/ast_gate.py",
            "proofgate/mcp_two_gate_direct_bypass_guard.py",
            "formal/ProofGateMcpTwoGateDirectBypassSoundness.lean",
            "tests/test_mcp_two_gate_direct_bypass_guard.py",
        ]
        report_rel = REPO_ROOT / "tests" / "mcp_two_gate_pytest_report.json"
        if report_rel.is_file():
            checked_rel_paths.append("tests/mcp_two_gate_pytest_report.json")

        for rel in checked_rel_paths:
            fpath = REPO_ROOT / rel
            self.assertTrue(fpath.is_file(), f"Missing expected file: {rel}")
            raw = fpath.read_bytes()
            self.assertEqual(count_chr36_in_bytes(raw), 0, f"chr(36) == 0 violated in {rel}")
            txt = raw.decode("utf-8")
            self.assertNotIn("/" + "home" + "/" + "alp", txt, f"Host path leak in {rel}")

        lean_txt = (REPO_ROOT / "formal" / "ProofGateMcpTwoGateDirectBypassSoundness.lean").read_text(encoding="utf-8")
        self.assertIn("set_option autoImplicit false", lean_txt)
        self.assertIn("set_option warningAsError true", lean_txt)
        theorems = re.findall(r"(?m)^theorem\s+([A-Za-z0-9_]+)\b", lean_txt)
        self.assertEqual(len(theorems), 16)
        for thm in theorems:
            self.assertIn(f"#print axioms {thm}", lean_txt)
        no_block = re.sub(r"/-([\s\S]*?)-/", " ", lean_txt)
        joined_code = re.sub(r"--[^\n]*", "", no_block)
        self.assertIsNone(re.search(r"\bsorry\b", joined_code))
        self.assertIsNone(re.search(r"\bdecide\b", joined_code))

    def test_19_canonicalize_and_egress_scrubber_idempotence(self) -> None:
        base, spoof = canonicalize_mcp_tool_name("custom_mcp__abc123:alplab_oku")
        self.assertEqual(base, "alplab_oku")
        self.assertFalse(spoof)

        dirty = {
            self.sym36 + "schema": "https://json.schemastore.org/sarif-2.1.0.json",
            "nested": ["cost " + self.sym36 + "5", ("ok", self.sym36)],
        }
        scrub1 = enforce_zero_chr36_egress(dirty)
        scrub2 = enforce_zero_chr36_egress(scrub1)
        self.assertEqual(scrub1, scrub2)
        self.assertEqual(count_chr36_in_bytes(assert_chr36_zero_invariant(scrub1)), 0)

        st = run_two_gate_self_test()
        self.assertEqual(st["verdict"], "ACCEPT")
        self.assertEqual(st["chr36_count"], 0)


if __name__ == "__main__":
    unittest.main()
