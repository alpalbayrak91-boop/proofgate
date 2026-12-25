# SPDX-License-Identifier: MIT
"""Regression tests for SARIF 2.1.0 --sarif-out schema validity, proofgate-mcp clean exit, and PG-LEAN-013 dedup."""
from __future__ import annotations

import io
import json
import pathlib
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from unittest import mock

from proofgate import cli, mcp_server
from proofgate.lean_gate import check_lean_source
from proofgate.sarif_export import export_sarif, findings_from_gate_result

DOLLAR = chr(36)
SCHEMA_KEY = DOLLAR + "schema"
SARIF_210_ROOT_KEYS = frozenset({SCHEMA_KEY, "version", "runs", "inlineExternalProperties", "properties"})


class TestSarifOutSchemaValidity(unittest.TestCase):
    def test_sarif_out_default_emits_valid_sarif_210_schema_key_and_preserves_dollar(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            lean_file = root / "DollarSorry.lean"
            lean_file.write_text(
                f"set_option autoImplicit false\ndef f (x : Nat) := id {DOLLAR} x\ntheorem bad : True := by sorry\n",
                encoding="utf-8",
            )
            sarif_path = root / "out.sarif"
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = cli.main(["check-lean", str(lean_file), "--sarif-out", str(sarif_path)])
            self.assertEqual(rc, 1)
            sarif_raw = sarif_path.read_text(encoding="utf-8")
            doc = json.loads(sarif_raw)
            self.assertIn(SCHEMA_KEY, doc)
            self.assertNotIn("sarif_schema_uri", doc)
            self.assertTrue(set(doc.keys()).issubset(SARIF_210_ROOT_KEYS), f"Unexpected SARIF root keys: {set(doc.keys())}")
            self.assertEqual(doc["version"], "2.1.0")
            self.assertIsInstance(doc["runs"], list)
            self.assertGreaterEqual(len(doc["runs"]), 1)
            self.assertNotIn("USD_", sarif_raw)

    def test_sarif_out_format_sarif_stdout_and_file_match_default_schema(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            lean_file = root / "Bad.lean"
            lean_file.write_text("theorem bad : True := by sorry\n", encoding="utf-8")
            sarif_path = root / "out.sarif"
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = cli.main(["check-lean", str(lean_file), "--format", "sarif", "--sarif-out", str(sarif_path)])
            self.assertEqual(rc, 1)
            stdout_doc = json.loads(buf.getvalue())
            file_doc = json.loads(sarif_path.read_text(encoding="utf-8"))
            self.assertIn(SCHEMA_KEY, stdout_doc)
            self.assertIn(SCHEMA_KEY, file_doc)
            self.assertNotIn("sarif_schema_uri", stdout_doc)
            self.assertNotIn("sarif_schema_uri", file_doc)

    def test_emit_gate_output_with_zero_chr36_explicitly_strips_dollar(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            sarif_path = root / "out_k3.sarif"
            res = check_lean_source("theorem bad : True := by sorry\n", strict=True).to_dict()
            buf = io.StringIO()
            with redirect_stdout(buf):
                cli._emit_gate_output(
                    res,
                    fmt="json",
                    artifact_uri="Bad.lean",
                    source="theorem bad : True := by sorry\n",
                    sarif_out=sarif_path,
                    zero_chr36=True,
                )
            sarif_raw = sarif_path.read_text(encoding="utf-8")
            self.assertNotIn(DOLLAR, sarif_raw)
            doc = json.loads(sarif_raw)
            self.assertNotIn("sarif_schema_uri", doc)
            self.assertNotIn(SCHEMA_KEY, doc)
            self.assertEqual(doc.get("version"), "2.1.0")
            self.assertTrue(set(doc.keys()).issubset({"version", "runs", "inlineExternalProperties", "properties"}))


    def test_export_sarif_kural3_zero_chr36_matches_cli_and_oasis_contract(self) -> None:
        from proofgate.sarif_export import SarifFinding, export_sarif

        finding = SarifFinding(
            rule_id="PG-LEAN-001",
            violation_code="REJECT_LEAN_SORRY",
            message=f"incomplete proof near {DOLLAR}x",
            artifact_uri="Demo.lean",
            start_line=1,
            snippet=f"theorem t : 1 = 1 := by {DOLLAR}tactic",
        )
        doc_k3 = export_sarif([finding], kural3_zero_chr36=True)
        raw_k3 = json.dumps(doc_k3, indent=2, ensure_ascii=False)
        self.assertNotIn(DOLLAR, raw_k3)
        self.assertNotIn("sarif_schema_uri", doc_k3)
        self.assertNotIn(SCHEMA_KEY, doc_k3)
        self.assertEqual(doc_k3.get("version"), "2.1.0")
        self.assertTrue(set(doc_k3.keys()).issubset({"version", "runs", "inlineExternalProperties", "properties"}))

        doc_norm = export_sarif([finding], kural3_zero_chr36=False)
        self.assertIn(SCHEMA_KEY, doc_norm)
        self.assertNotIn("sarif_schema_uri", doc_norm)
        self.assertIn(DOLLAR, json.dumps(doc_norm))


class TestMcpServerMissingExtraCleanExit(unittest.TestCase):
    def test_main_without_mcp_returns_2_and_clean_stderr_no_traceback(self) -> None:
        err = io.StringIO()
        with mock.patch.object(
            mcp_server,
            "create_fastmcp_server",
            side_effect=RuntimeError("Optional dependency `mcp` is required"),
        ), redirect_stderr(err):
            rc = mcp_server.main([])
        self.assertEqual(rc, 2)
        msg = err.getvalue()
        self.assertIn("proofgate-mcp:", msg)
        self.assertIn("Optional dependency `mcp` is required", msg)
        self.assertNotIn("Traceback", msg)

    def test_self_test_without_mcp_returns_2_and_clean_stderr_no_traceback(self) -> None:
        err = io.StringIO()
        with mock.patch.object(
            mcp_server,
            "create_fastmcp_server",
            side_effect=RuntimeError("Optional dependency `mcp` is required"),
        ), redirect_stderr(err):
            rc = mcp_server.main(["--self-test"])
        self.assertEqual(rc, 2)
        msg = err.getvalue()
        self.assertIn("proofgate-mcp:", msg)
        self.assertNotIn("Traceback", msg)


class TestPgLean013NoDoubleReporting(unittest.TestCase):
    def test_single_line_implemented_by_emits_single_pg_lean_013_finding(self) -> None:
        src = "set_option autoImplicit false\n@[implemented_by id] def f (x : Nat) : Nat := x\n#print axioms f\n"
        res = check_lean_source(src, strict=True).to_dict()
        self.assertEqual(res["verdict"], "REJECT")
        unsafe_findings = [f for f in res["findings"] if f["code"] == "REJECT_UNSAFE_LEAN_ATTRIBUTE"]
        self.assertEqual(len(unsafe_findings), 1, f"Expected 1 PG-LEAN-013 finding, got {unsafe_findings}")
        sarif = export_sarif(findings_from_gate_result(res, artifact_uri="Bad.lean", source=src))
        pg013 = [r for r in sarif["runs"][0]["results"] if r["ruleId"] == "PG-LEAN-013"]
        self.assertEqual(len(pg013), 1)

    def test_multiline_compound_extern_attribute_still_rejected(self) -> None:
        src = "set_option autoImplicit false\n@[inline,\n  extern \"c_fn\"]\ndef g (x : Nat) : Nat := x\n#print axioms g\n"
        res = check_lean_source(src, strict=True).to_dict()
        self.assertEqual(res["verdict"], "REJECT")
        unsafe_findings = [f for f in res["findings"] if f["code"] == "REJECT_UNSAFE_LEAN_ATTRIBUTE"]
        self.assertEqual(len(unsafe_findings), 1)


if __name__ == "__main__":
    unittest.main()
