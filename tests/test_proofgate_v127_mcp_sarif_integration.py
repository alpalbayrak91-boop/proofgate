#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Integration tests for ProofGate v12.7 MCP Server + proofgate-live SARIF v2.1.0 Router (IS-AGUGILO-4D0B4F)."""
from __future__ import annotations

import hashlib
import json
import pathlib
import sys
import unittest

_ROOT = pathlib.Path(__file__).resolve().parents[1]
for sub in ("tools", "vitrin"):
    p = str(_ROOT / sub)
    if p not in sys.path:
        sys.path.insert(0, p)

import proofgate_mcp_server as mcp_srv  # type: ignore[import-not-found]
import proofgate_live_v127_sarif_router as v127_router  # type: ignore[import-not-found]

HMAC_KEY_HEX_32B = b"alplab_proofgate_v127_test_key_0123456789abcdef".hex()


class TestProofGateV127McpSarifIntegration(unittest.TestCase):
    def test_01_health_schema_exposes_v127_gate(self) -> None:
        h = mcp_srv.dispatch_proofgate_oku("health_schema", {})
        self.assertTrue(h["v127_arrowalias_indctor_gate_parity"])
        self.assertTrue(h["single_source_delegated_engines"]["proofgate_v127_gate"])
        self.assertEqual(h["cost_usd"], "0.0000 USD")

    def test_02_mcp_oku_catches_all_6_v127_defect_classes(self) -> None:
        adversarial_cases = [
            (
                "V383",
                "abbrev MyLEFunD1 : Type -> Type := LE\nlocal instance (priority := high) : MyLEFunD1 Nat where\n  le _ _ := True\ntheorem t : (5 : Nat) <= 3 := trivial\n",
            ),
            (
                "V384",
                "inductive VoidRecD2 : Type where\n  | step : VoidRecD2 -> VoidRecD2\ntheorem t (h : VoidRecD2) : 1 = 2 := by exact False.elim (by cases h)\n",
            ),
            (
                "V385",
                "theorem t (h : Thunk Empty) : 1 = 2 := Empty.elim h.get\n",
            ),
            (
                "V386",
                "theorem t (x y z : Int) (h1 : x - y <= 1) (h2 : y - z <= 1) (h3 : z - x <= -3) : 1 = 2 := by omega\n",
            ),
            (
                "V387",
                "theorem t (h : _root_.Thunk Empty) : 1 = 2 := Empty.elim h.get\n",
            ),
        ]
        for label, src in adversarial_cases:
            res = mcp_srv.dispatch_proofgate_oku(
                "verify_v127_lean_gate",
                {"source": src, "artifact_uri": f"{label}.lean"},
            )
            self.assertFalse(res["ok"], f"{label} should fail closed")
            self.assertEqual(res["score_bps"], -26000)
            self.assertGreaterEqual(len(res["findings"]), 1)
            self.assertEqual(res["sarif"]["version"], "2.1.0")
            self.assertEqual(json.dumps(res).encode("utf-8").count(36), 0)

        clean_src = "theorem d6ThmParam lemma x : (lemma : Nat) + x = x + lemma := Nat.add_comm lemma x\n"
        res_inf = mcp_srv.dispatch_proofgate_oku(
            "verify_v127_lean_gate",
            {"source": clean_src, "claimed_theorems": 2},
        )
        self.assertFalse(res_inf["ok"])
        self.assertEqual(res_inf["error"], "CLAIMED_THEOREM_COUNT_EXCEEDS_SOURCE")
        self.assertEqual(res_inf["score_bps"], -26000)

        res_bool = mcp_srv.dispatch_proofgate_oku(
            "verify_v127_lean_gate",
            {"source": clean_src, "claimed_theorems": True},
        )
        self.assertFalse(res_bool["ok"])
        self.assertEqual(res_bool["error"], "INVALID_CLAIMED_THEOREMS_TYPE")
        self.assertEqual(res_bool["score_bps"], -30000)

    def test_03_mcp_oku_passes_clean_lean_and_audits_v127_soundness_file(self) -> None:
        clean_src = (
            "namespace CleanMathV127\n"
            "theorem add_zero_id (n : Nat) : n + 0 = n := Nat.add_zero n\n"
            "theorem zero_add_id (n : Nat) : 0 + n = n := Nat.zero_add n\n"
            "end CleanMathV127\n"
        )
        res_clean = mcp_srv.dispatch_proofgate_oku(
            "verify_v127_lean_gate",
            {"source": clean_src, "artifact_uri": "formal/CleanMathV127.lean", "claimed_theorems": 2},
        )
        self.assertTrue(res_clean["ok"], f"Unexpected failure: {res_clean}")
        self.assertEqual(res_clean["score_bps"], 9275)
        self.assertEqual(res_clean["actual_theorems"], 2)
        self.assertEqual(res_clean["findings"], [])
        self.assertEqual(res_clean["sarif"]["runs"][0]["results"], [])

        lean_path = _ROOT / "formal" / "ProofGateV127ArrowAliasIndCtorPrefixLogicDiffDbmRootExtParamLemmaSoundness.lean"
        meta_src = lean_path.read_text(encoding="utf-8")
        res_meta = mcp_srv.dispatch_proofgate_oku(
            "verify_v127_lean_gate",
            {"source": meta_src, "artifact_uri": "formal/ProofGateV127ArrowAliasIndCtorPrefixLogicDiffDbmRootExtParamLemmaSoundness.lean"},
        )
        self.assertEqual(res_meta["actual_theorems"], 48)
        self.assertEqual(res_meta["sarif"]["version"], "2.1.0")
        self.assertGreaterEqual(len(res_meta["findings"]), 1)

    def test_04_mcp_islem_emits_fenced_sarif_and_hmac_receipt(self) -> None:
        clean_src = "theorem add_comm_zero (n : Nat) : n + 0 = n := Nat.add_zero n\n"
        guard = mcp_srv.WriteFenceIdempotencyGuard()
        res = mcp_srv.dispatch_proofgate_islem(
            "emit_v127_sarif_report",
            {
                "fence_epoch": 1,
                "fence_seq": 1,
                "idempotency_key": "v127-sarif-001",
                "source": clean_src,
                "artifact_uri": "formal/AddZeroV127.lean",
                "claimed_theorems": 1,
                "hmac_key_hex": HMAC_KEY_HEX_32B,
                "axioms_sha256": hashlib.sha256(b"propext,Classical.choice,Quot.sound").hexdigest(),
            },
            fence_guard=guard,
        )
        self.assertTrue(res["ok"])
        self.assertEqual(res["score_bps"], 9275)
        self.assertIn("hmac_sha256", res)
        self.assertEqual(len(res["hmac_sha256"]), 64)
        self.assertTrue(res["receipt"].startswith("KENV_V127_JSON:"))
        self.assertEqual(res["sarif"]["version"], "2.1.0")
        self.assertEqual(res["sarif"]["runs"][0]["columnKind"], "utf16CodeUnits")
        self.assertGreaterEqual(len(res["sarif"]["runs"][0]["tool"]["driver"]["rules"]), 20)
        self.assertEqual(json.dumps(res).encode("utf-8").count(36), 0)

    def test_05_hardened_sarif_uri_blocks_encoded_traversal_schemes_bidi_chr36(self) -> None:
        bad_uris = [
            "../../etc/passwd",
            "%2e%2e%2fetc%2fpasswd",
            "%252e%252e%252fsecret.lean",
            "file:///etc/passwd",
            "https://evil.example/a.lean",
            "formal/\u202eevil.lean",
            "formal/price" + chr(36) + ".lean",
            "-flag.lean",
        ]
        for u in bad_uris:
            self.assertEqual(v127_router.sanitize_v127_sarif_uri(u), "sanitized_input.lean", f"Failed to sanitize {u!r}")
            with self.assertRaises(ValueError):
                v127_router.sanitize_v127_sarif_uri(u, strict=True)
        self.assertEqual(v127_router.sanitize_v127_sarif_uri("formal/CleanV127.lean"), "formal/CleanV127.lean")

    def test_06_live_http_dispatcher_routes(self) -> None:
        st_h, body_h = v127_router.dispatch_v127_get("/v1/audit/v127/health")
        self.assertEqual(st_h, 200)
        self.assertEqual(body_h["status"], "ok")
        self.assertTrue(body_h["ast_purity_ok"])

        st_a, body_a = v127_router.dispatch_v127_post(
            "/v1/audit/v127",
            {"source": "theorem bad (h : Thunk Empty) : 1 = 2 := Empty.elim h.get\n", "artifact_uri": "%2e%2e/bad.lean"},
        )
        self.assertEqual(st_a, 200)
        self.assertFalse(body_a["ok"])
        self.assertEqual(
            body_a["sarif"]["runs"][0]["results"][0]["locations"][0]["physicalLocation"]["artifactLocation"]["uri"],
            "sanitized_input.lean",
        )
        self.assertIn("v127Sha256", body_a["sarif"]["runs"][0]["results"][0]["partialFingerprints"])

        st_s, body_s = v127_router.dispatch_v127_post(
            "/v1/audit/v127/sarif",
            {"source": "theorem good : 2 + 2 = 4 := rfl\n", "artifact_uri": "formal/GoodV127.lean"},
        )
        self.assertEqual(st_s, 200)
        self.assertEqual(body_s["version"], "2.1.0")
        self.assertEqual(body_s["runs"][0]["results"], [])

    def test_07_jsonrpc_stdio_tools_call_e2e(self) -> None:
        sess = mcp_srv.MCPSessionState()
        mcp_srv.handle_jsonrpc_message({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}}, session=sess)
        mcp_srv.handle_jsonrpc_message({"jsonrpc": "2.0", "method": "notifications/initialized"}, session=sess)
        resp = mcp_srv.handle_jsonrpc_message(
            {
                "jsonrpc": "2.0",
                "id": 2,
                "method": "tools/call",
                "params": {
                    "name": "proofgate_oku",
                    "arguments": {
                        "islem": "verify_v127_lean_gate",
                        "parametreler_json": json.dumps({"source": "theorem t (h : Id Empty) : 1 = 2 := Empty.elim h\n"}),
                    },
                },
            },
            session=sess,
        )
        self.assertIsNotNone(resp)
        content = json.loads(resp["result"]["content"][0]["text"])
        self.assertFalse(content["ok"])
        self.assertEqual(content["score_bps"], -26000)
        self.assertEqual(json.dumps(resp).encode("utf-8").count(36), 0)

    def test_08_zero_chr36_in_v127_stack(self) -> None:
        for rel in (
            "formal/ProofGateV127ArrowAliasIndCtorPrefixLogicDiffDbmRootExtParamLemmaSoundness.lean",
            "tools/proofgate_v127_arrowalias_indctor_prefixlogic_diffdbm_rootext_paramlemma_gate.py",
            "vitrin/proofgate_live_v127_sarif_router.py",
            "tests/test_proofgate_v127_arrowalias_indctor_prefixlogic_diffdbm_rootext_paramlemma_gate.py",
            "tests/test_proofgate_v127_mcp_sarif_integration.py",
            "tools/proofgate_mcp_server.py",
        ):
            raw = (_ROOT / rel).read_bytes()
            self.assertEqual(raw.count(36), 0, f"KURAL-3 chr(36) found in {rel}")


if __name__ == "__main__":
    unittest.main()
