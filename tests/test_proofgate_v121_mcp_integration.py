#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Unit & MCP integration tests for ProofGate v12.1 pre-gate upgrade in tools/proofgate_mcp_server.py (EYLEM-82)."""
from __future__ import annotations

import hashlib
import pathlib
import sys
import unittest

_ROOT = pathlib.Path(__file__).resolve().parent.parent
_TOOLS = _ROOT / "tools"
for _p in (str(_ROOT), str(_TOOLS)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import proofgate_mcp_server as mcp_srv  # type: ignore[import-not-found]
import proofgate_v121_spacedinterp_inchain_forall_order_voidind_sealer_gate as v121  # type: ignore[import-not-found]


VALID_HMAC_KEY_HEX = bytes(range(32)).hex()
AXIOMS_SHA = hashlib.sha256(b"propext\nQuot.sound\n").hexdigest()
CLEAN_LEAN_SRC = "theorem add_zero_ok (n : Nat) : n + 0 = n := Nat.add_zero n\n"


class TestProofGateV121McpIntegration(unittest.TestCase):
    def test_01_health_schema_exposes_v121_gate(self) -> None:
        hs = mcp_srv.dispatch_proofgate_oku("health_schema", {})
        self.assertTrue(hs["v121_spacedinterp_inchain_order_sealer_gate_parity"])
        self.assertTrue(hs["single_source_delegated_engines"]["proofgate_v121_gate"])
        self.assertTrue(hs["v120_interpcomment_negbool_gate_parity"])
        self.assertTrue(hs["single_source_delegated_engines"]["proofgate_v120_gate"])

    def test_02_verify_v121_catches_v121_defect_classes(self) -> None:
        cases = [
            ("V347_bidi", "theorem t : True := trivial -- \u202e hidden\n"),
            ("V348_inchain_forall", "open Nat in theorem bad : forall (n : Nat) (h : n < 0), False := by omega\n"),
            ("V349_strict_irrefl", "theorem bad (n : Nat) (h : n < n) : False := by omega\n"),
            ("V349_cross_order", "theorem bad (a b : Nat) (h1 : a < b) (h2 : b <= a) : False := by omega\n"),
            ("V350_zero_ctor", "inductive MyVoid : Prop\ntheorem bad (h : MyVoid) : False := nomatch h\n"),
            ("V351_attr_axiom", "@[simp] axiom cheat : False\n"),
            ("V351_skip_tc", "set_option debug.skipKernelTC true\ntheorem t : True := trivial\n"),
        ]
        for label, lean_src in cases:
            with self.subTest(case=label):
                res = mcp_srv.dispatch_proofgate_oku("verify_v121_lean_gate", {"lean_source": lean_src})
                self.assertFalse(res["ok"], f"Expected rejection for {label}")
                self.assertEqual(res["version"], "12.1.0")
                self.assertGreater(res["preflight_findings_count"], 0)

    def test_03_verify_v121_and_legacy_v120_alias_seal_clean_source(self) -> None:
        params = {
            "lean_source": CLEAN_LEAN_SRC,
            "hmac_key_hex": VALID_HMAC_KEY_HEX,
            "axioms_sha256": AXIOMS_SHA,
            "lean_version": "4.36.0",
            "formal_theorems": 1,
        }
        res_v121 = mcp_srv.dispatch_proofgate_oku("verify_v121_lean_gate", params)
        self.assertTrue(res_v121["ok"], res_v121)
        self.assertEqual(res_v121["version"], "12.1.0")
        self.assertIsNotNone(res_v121.get("receipt"))
        self.assertTrue(str(res_v121["receipt"]).startswith(v121.EXPECTED_PREFIX))

        res_alias = mcp_srv.dispatch_proofgate_oku("verify_v120_lean_gate", params)
        self.assertTrue(res_alias["ok"], res_alias)
        self.assertEqual(res_alias["version"], "12.1.0")
        self.assertEqual(res_alias["receipt"], res_v121["receipt"])

    def test_04_verify_v121_fail_closed_on_invalid_sealer_inputs(self) -> None:
        bad_ver = mcp_srv.dispatch_proofgate_oku(
            "verify_v121_lean_gate",
            {
                "lean_source": CLEAN_LEAN_SRC,
                "hmac_key_hex": VALID_HMAC_KEY_HEX,
                "axioms_sha256": AXIOMS_SHA,
                "lean_version": "4.34.0",
                "formal_theorems": 1,
            },
        )
        self.assertFalse(bad_ver["ok"])
        self.assertEqual(bad_ver["version"], "12.1.0")
        self.assertEqual(bad_ver["error"], "LEAN_VERSION_BELOW_MIN_SEMVER")

    def test_05_preflight_live_mcp_call_blocks_v121_and_legacy_param(self) -> None:
        bad_src = "theorem bad (n : Nat) (h : n < 0) : False := by omega\n"
        for key in ("lean_source_v121", "lean_source_v120"):
            with self.subTest(param_key=key):
                res = mcp_srv.dispatch_proofgate_oku(
                    "preflight_live_mcp_call",
                    {"tool_name": "alplab_oku", key: bad_src},
                )
                self.assertFalse(res["allowed"])
                self.assertTrue(res["reason_code"].startswith("DENY_V121_"))
                self.assertGreater(len(res["v121_findings"]), 0)

    def test_06_emit_v121_sarif_report_and_legacy_alias(self) -> None:
        bad_src = "@[simp] axiom cheat : False\n"
        res = mcp_srv.dispatch_proofgate_islem(
            "emit_v121_sarif_report",
            {"lean_source": bad_src, "artifact_uri": "formal/Sample.lean"},
        )
        self.assertFalse(res["ok"])
        self.assertEqual(res["version"], "12.1.0")
        self.assertGreater(res["preflight_findings_count"], 0)
        self.assertEqual(res["sarif"]["version"], "2.1.0")

        res_alias = mcp_srv.dispatch_proofgate_islem(
            "emit_v120_sarif_report",
            {"lean_source": bad_src, "artifact_uri": "formal/Sample.lean"},
        )
        self.assertEqual(res_alias["version"], "12.1.0")
        self.assertEqual(res_alias["preflight_findings_count"], res["preflight_findings_count"])

    def test_07_zero_chr36_in_v121_mcp_stack(self) -> None:
        for rel in (
            "tools/proofgate_v121_spacedinterp_inchain_forall_order_voidind_sealer_gate.py",
            "tools/proofgate_mcp_server.py",
            "tests/test_proofgate_v121_mcp_integration.py",
        ):
            raw = (_ROOT / rel).read_text(encoding="utf-8")
            self.assertEqual(raw.count(chr(36)), 0, f"chr(36) found in {rel}")


if __name__ == "__main__":
    unittest.main()
