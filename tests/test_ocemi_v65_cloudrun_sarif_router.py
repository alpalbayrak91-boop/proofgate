# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Comprehensive Unit, HTTP/SARIF v2.1.0, CLI, ActionRunner & PBT Suite for ProofGate OC-EMI v6.5.0.

Package  : FLEX-202611281527-E581B5 | Topic: KONU-4-ONCU-ARGE-VITRIN
Work Item: IS-K4-OCEMI-V65-CLOUDRUN-SARIF-CATALOG-20261128
Zero ASCII-36 bytes (USD only, KURAL-3).
"""
from __future__ import annotations

from http.server import ThreadingHTTPServer
import json
import os
import pathlib
import tempfile
import threading
import unittest
from unittest.mock import patch
import urllib.error
import urllib.request
from typing import Any, Dict, Optional, Tuple

from proofgate import action_runner
from proofgate import cli
from proofgate import ocemi_cloudrun_sarif_v65_router as v65
from proofgate import ocemi_v64_arity_cqvs_charlex_gate as v64
from proofgate import sarif_export


def _live_http_call(
    base: str,
    path: str,
    payload: Optional[bytes] = None,
    content_type: str = "application/json",
) -> Tuple[int, str, Dict[str, Any]]:
    url = f"{base}{path}"
    if payload is None:
        req = urllib.request.Request(url, method="GET")
    else:
        req = urllib.request.Request(
            url,
            data=payload,
            headers={"Content-Type": content_type},
            method="POST",
        )
    try:
        with urllib.request.urlopen(req, timeout=10) as resp:
            raw = resp.read()
            assert raw.count(36) == 0
            return resp.status, resp.headers.get("Content-Type", ""), json.loads(raw.decode("utf-8"))
    except urllib.error.HTTPError as err:
        raw = err.read()
        assert raw.count(36) == 0
        return err.code, err.headers.get("Content-Type", ""), json.loads(raw.decode("utf-8"))


class TestOcEmiV65CloudRunSarifRouter(unittest.TestCase):
    def test_01_cr_d6_closes_three_live_v64_frame_suspension_false_negatives(self) -> None:
        src_d6a = (
            "def outer():\n"
            "    shared_x = 10\n"
            "    def gen():\n"
            "        nonlocal shared_x\n"
            "        for _ in range(3):\n"
            "            val = shared_x * 2\n"
            "            yield val\n"
            "    return gen\n"
        )
        self.assertEqual(v64.audit_ocemi_v64_source(src_d6a), [])
        f_d6a = v65.audit_ocemi_v65_python_source(src_d6a)
        self.assertEqual(len(f_d6a), 1)
        self.assertEqual(f_d6a[0].rule_id, "PG-OCEMI-FS01")
        self.assertEqual(f_d6a[0].violation_code, "REJECT_OCEMI_FS01_LOOP_BACKEDGE_YIELD")

        src_d6b = (
            "SHARED_BIAS = 4\n"
            "async def collect_biased(astream):\n"
            "    global SHARED_BIAS\n"
            "    return [elem + SHARED_BIAS async for elem in astream]\n"
        )
        self.assertEqual(v64.audit_ocemi_v64_source(src_d6b), [])
        f_d6b = v65.audit_ocemi_v65_python_source(src_d6b)
        self.assertEqual(len(f_d6b), 1)
        self.assertEqual(f_d6b[0].rule_id, "PG-OCEMI-FS02")
        self.assertEqual(f_d6b[0].violation_code, "REJECT_OCEMI_FS02_ASYNC_COMPREHENSION")

        src_d6c = (
            "SHARED_BAL = 100\n"
            "async def credit(step_coro):\n"
            "    global SHARED_BAL\n"
            "    SHARED_BAL += await step_coro()\n"
            "    ocemi_barrier()\n"
            "    return SHARED_BAL\n"
        )
        self.assertEqual(v64.audit_ocemi_v64_source(src_d6c), [])
        f_d6c = v65.audit_ocemi_v65_python_source(src_d6c)
        self.assertEqual(len(f_d6c), 1)
        self.assertEqual(f_d6c[0].rule_id, "PG-OCEMI-FS03")
        self.assertEqual(f_d6c[0].violation_code, "REJECT_OCEMI_FS03_AUGASSIGN_SUSPENSION")

        src_safe = (
            "SHARED_BAL = 100\n"
            "async def credit_safe(step_coro):\n"
            "    global SHARED_BAL\n"
            "    delta = await step_coro()\n"
            "    ocemi_barrier()\n"
            "    SHARED_BAL = SHARED_BAL + delta\n"
            "    return SHARED_BAL\n"
        )
        self.assertEqual(v65.audit_ocemi_v65_python_source(src_safe), [])

    def test_02_cr_d3_utf8_col_offset_to_sarif_utf16_code_units_exactness(self) -> None:
        py_src = (
            "G = 1\n"
            "def gen():\n"
            "    global G\n"
            "    tag = '\u00f6\u2200\U0001f680'; yield G\n"
            "    return G + len(tag)\n"
        )
        findings = v65.audit_ocemi_v65_python_source(py_src, artifact_uri="pkg/mod_utf16.py")
        self.assertEqual(len(findings), 1)
        f0 = findings[0]
        line4 = py_src.splitlines()[3]
        cp_idx = line4.index("yield G")
        expected_utf16_col = v65.utf16_units_len(line4[:cp_idx]) + 1
        raw_utf8_col_1based = len(line4[:cp_idx].encode("utf-8")) + 1
        self.assertNotEqual(expected_utf16_col, raw_utf8_col_1based)
        self.assertEqual(f0.column, expected_utf16_col)
        self.assertGreater(f0.end_column, f0.column)
        self.assertGreater(f0.char_length_utf16, 0)
        self.assertIn("yield G", f0.snippet)

        sarif_doc = v65.export_ocemi_v65_sarif_210(findings)
        reg = sarif_doc["runs"][0]["results"][0]["locations"][0]["physicalLocation"]["region"]
        self.assertEqual(reg["startColumn"], expected_utf16_col)
        self.assertEqual(reg["charLength"], f0.char_length_utf16)
        self.assertIn("yield G", reg["snippet"]["text"])

    def test_03_cr_d4_catalog_github_code_scanning_and_sarif_export_16_codes(self) -> None:
        self.assertEqual(len(v65.OCEMI_V65_SARIF_RULES), 8)
        self.assertEqual(len(v65.VIOLATION_TO_RULE_V65), 16)
        for idx, rule in enumerate(v65.OCEMI_V65_SARIF_RULES):
            props = rule["properties"]
            self.assertEqual(props["precision"], "very-high")
            self.assertIn("markdown", rule["help"])
            self.assertTrue(props["v593_theorems"])
            self.assertTrue(props["v65_theorems"])
            if idx in (4, 7):
                self.assertEqual(rule["defaultConfiguration"]["level"], "note")
                self.assertNotIn("security-severity", props)
            else:
                self.assertEqual(rule["defaultConfiguration"]["level"], "error")
                self.assertIsInstance(props["security-severity"], str)
                self.assertGreaterEqual(float(props["security-severity"]), 8.0)

        for vcode, expected_rule in v65.VIOLATION_TO_RULE_V65.items():
            self.assertEqual(sarif_export.rule_id_for_violation(vcode), expected_rule)

    def test_04_cr_d5_duplicate_key_json_rejected_and_tier_notes_live(self) -> None:
        dup_json = (
            b'{"source": "G = 1\\ndef gen():\\n    global G\\n    if G > 0:\\n        yield G\\n        return G\\n",'
            b' "source": "def clean():\\n    return 1\\n"}'
        )
        with self.assertRaises(ValueError):
            v65.strict_rfc8259_json_loads_v65(dup_json)

        st_dup, _, body_dup = v65.handle_ocemi_v65_cloudrun_http(
            "POST", "/v2/ocemi-v65", {"Content-Type": "application/json"}, dup_json
        )
        self.assertEqual(st_dup, 422)
        self.assertEqual(body_dup.count(36), 0)

        st_note, resp_note = v65.handle_ocemi_v65_http_audit(
            {
                "source": "def ok(a, b):\n    return a + b\n",
                "tier31_source": "def f(x):\n    t1 = x * 3\n    x = x + 10\n    return t1\n",
                "tier32_source": "def g(x, y):\n    dead = x // y\n    return x + y\n",
            }
        )
        self.assertEqual(st_note, 200)
        self.assertEqual(resp_note["verdict"], "ACCEPT")
        self.assertEqual(resp_note["error_findings_count"], 0)
        self.assertGreaterEqual(resp_note["note_findings_count"], 2)
        rule_ids = {f["rule_id"] for f in resp_note["findings"]}
        self.assertIn("PG-TIER31-001", rule_ids)
        self.assertIn("PG-TIER32-001", rule_ids)

        st_strict, resp_strict = v65.handle_ocemi_v65_http_audit(
            {
                "tier32_source": "def g(x, y):\n    dead = x // y\n    return x + y\n",
                "fail_on_notes": True,
                "fail_on_findings": True,
            }
        )
        self.assertEqual(st_strict, 422)
        self.assertEqual(resp_strict["verdict"], "REJECT")

    def test_05_cr_d1_and_d7_live_http_server_routes_rules_and_query_params(self) -> None:
        srv = ThreadingHTTPServer(("127.0.0.1", 0), v65.OcEmiV65CloudRunHTTPHandler)
        port = srv.server_address[1]
        base = f"http://127.0.0.1:{port}"
        th = threading.Thread(target=srv.serve_forever, daemon=True)
        th.start()
        try:
            for h_path in ("/healthz", "/v1/audit/v62/ocemi-sarif/health", "/v2/ocemi-v65/health"):
                st_h, _, b_h = _live_http_call(base, h_path)
                self.assertEqual(st_h, 200)
                self.assertEqual(b_h["catalog_rule_count"], 8)
                self.assertEqual(b_h["violation_code_count"], 16)

            st_r, _, b_r = _live_http_call(base, "/v2/ocemi-v65/rules")
            self.assertEqual(st_r, 200)
            self.assertEqual(len(b_r["rules"]), 8)
            self.assertEqual(b_r["foundation_episode"], "V15-TUR-20261128152724-DA9A0A")

            haz_payload = json.dumps(
                {
                    "source": (
                        "SHARED_BIAS = 4\n"
                        "async def collect_biased(astream):\n"
                        "    global SHARED_BIAS\n"
                        "    return [elem + SHARED_BIAS async for elem in astream]\n"
                    )
                }
            ).encode("utf-8")

            st_s1, ct_s1, doc_s1 = _live_http_call(base, "/v1/audit/v62/ocemi-sarif/sarif", haz_payload)
            self.assertEqual(st_s1, 200)
            self.assertIn("application/sarif+json", ct_s1)
            self.assertEqual(doc_s1["runs"][0]["results"][0]["ruleId"], "PG-OCEMI-FS02")

            st_s2, ct_s2, doc_s2 = _live_http_call(
                base, "/v2/ocemi-v65?format=sarif&fail_on_findings=1", haz_payload
            )
            self.assertEqual(st_s2, 422)
            self.assertIn("application/sarif+json", ct_s2)
            self.assertEqual(doc_s2["runs"][0]["results"][0]["ruleId"], "PG-OCEMI-FS02")
        finally:
            srv.shutdown()
            srv.server_close()
            th.join(timeout=5)

    def test_06_golden_56_benchmark_6ring_gate_pbt_cli_and_action_runner(self) -> None:
        bench = v65.evaluate_golden_56_benchmark_v65()
        self.assertEqual(bench["total_cases"], 56)
        self.assertEqual((bench["tp"], bench["fp"], bench["fn"], bench["tn"]), (35, 0, 0, 21))
        self.assertEqual(bench["f1"], 1.0)

        gate = v65.verify_pure_ast_6ring_gate_v65(pbt_trials=600)
        self.assertEqual(gate["co_names_count"], 0)
        self.assertEqual(gate["is_op_count"], 606)
        self.assertEqual(gate["dunders_invoked"], 0)
        self.assertEqual(gate["submodular_pockets"], 0)
        self.assertEqual(
            (gate["min_pass_bps"], gate["lock80_bps"], gate["live_99_bps"], gate["max_pass_bps"], gate["separation_gap_bps"]),
            (6000, 32520, 68294, 68640, 32800),
        )

        pbt = v65.run_sarif_utf16_and_cloudrun_pbt_v65(trials=400)
        self.assertEqual(pbt["utf16_regions_verified"], 400)
        self.assertEqual(pbt["duplicate_json_key_status"], 422)

        with tempfile.TemporaryDirectory() as td:
            sarif_p = pathlib.Path(td) / "v65.sarif.json"
            rc = cli.main(["check-ocemi-v65", "--self-test", "--pbt-trials", "300", "--sarif-out", str(sarif_p)])
            self.assertEqual(rc, 0)
            raw_sarif = sarif_p.read_bytes()
            self.assertEqual(raw_sarif.count(36), 0)

            py_file = pathlib.Path(td) / "clean_mod.py"
            py_file.write_text("def add(x, y):\n    return x + y\n", encoding="utf-8")
            out_sarif = pathlib.Path(td) / "act.sarif.json"
            with patch.dict(
                os.environ,
                {
                    "INPUT_MODE": "check-ocemi-v65",
                    "INPUT_TARGET": str(py_file),
                    "INPUT_FORMAT": "sarif",
                    "INPUT_SARIF_OUT": str(out_sarif),
                },
                clear=False,
            ):
                self.assertEqual(action_runner.run_from_env(), 0)
            self.assertTrue(out_sarif.is_file())
            self.assertEqual(out_sarif.read_bytes().count(36), 0)


if __name__ == "__main__":
    unittest.main()
