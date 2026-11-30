#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Pytest & Unittest Verification Suite for ProofGate-Live v2.7.0 + G91 SARIF v2.1.0 CI Bridge.

Package   : KOTA-K4-fsporkulub-202611300450
Work Item : IS-K4-PGLIVE-V270-G91-SARIF-CI-20261130
Topic     : KONU-4-ONCU-ARGE-VITRIN
Compliance: Zero warnings under python3 -W error, zero ASCII-36 bytes (USD only).
"""
from __future__ import annotations

import asyncio
from http.server import ThreadingHTTPServer
import json
from pathlib import Path
import random
import tempfile
import threading
from typing import Any, Dict, List, Tuple
import unittest
import urllib.request

from proofgate.g91_proteus_reforge_adaptr4j_gate import verify_pure_ast_zero_call
from proofgate.g91_proteus_reforge_adaptr4j_router import (
    G91_SARIF_RULES,
    ProofGateG91HTTPHandler,
    build_g91_fastapi_router,
    canonical_jcs_bytes,
    evaluate_g91_payload,
    g91_asgi_app,
    run_g91_sarif_cli,
)
from proofgate.live_v270_g91_ci_sarif_bridge import (
    audit_peer_files_syntax_and_kural3,
    build_rfc6962_merkle_certificate,
    check_github_sarif_v210_limits,
    rfc6962_leaf_hash,
    rfc6962_node_hash,
    run_ci_bridge_cli,
    run_v270_g91_ci_regression_suite,
    v270_g91_ci_release_6ring_gate_bps,
)


class _EvilInt(int):
    """Hostile int subclass whose multiplication breaks CPython singleton identity."""

    def __mul__(self, other: Any) -> int:
        return int(999)


def _run_asgi_sync(
    app: Any,
    method: str,
    path: str,
    query_string: str = "",
    headers: List[Tuple[bytes, bytes]] | None = None,
    body: bytes = b"",
) -> Tuple[int, Dict[str, str], bytes]:
    sent_events: List[Dict[str, Any]] = []
    body_delivered = False

    async def _receive() -> Dict[str, Any]:
        nonlocal body_delivered
        if not body_delivered:
            body_delivered = True
            return {"type": "http.request", "body": body, "more_body": False}
        return {"type": "http.disconnect"}

    async def _send(event: Dict[str, Any]) -> None:
        sent_events.append(event)

    scope = {
        "type": "http",
        "asgi": {"version": "3.0"},
        "method": method,
        "path": path,
        "query_string": query_string.encode("latin-1"),
        "headers": headers or [],
    }
    asyncio.run(app(scope, _receive, _send))
    start_ev = next(e for e in sent_events if e["type"] == "http.response.start")
    resp_hdrs = {k.decode("latin-1").lower(): v.decode("latin-1") for k, v in start_ev["headers"]}
    resp_body = b"".join(e.get("body", b"") for e in sent_events if e["type"] == "http.response.body")
    return int(start_ev["status"]), resp_hdrs, resp_body


def _clean_g91_payload() -> Dict[str, Any]:
    return {
        "artifact_uri": "proofgate/clean_plc_worker.py",
        "source": "import snap7\nplc = snap7.client.Client()\n",
        "declared_target": "siemens_s7",
        "stage_evidence": {
            "syntax": {"passed": True, "evidence_id": "ev-1"},
            "functional": {"passed": True, "evidence_id": "ev-2"},
            "behavioral_equiv": {"passed": True, "evidence_id": "ev-3"},
            "off_trigger": {"passed": True, "evidence_id": "ev-4"},
            "security": {"passed": True, "evidence_id": "ev-5"},
            "resource_ppa": {"passed": True, "evidence_id": "ev-6"},
        },
        "total_requests": 1000,
        "admitted_requests": 995,
        "failed_admitted": 2,
        "unit_factor_ratio": 1.0,
        "slo_latency_ms": 200.0,
        "breaker_timeout_ms": 350.0,
        "candidate_vectors": [
            [1.0, 0.0, 0.0, 0.0],
            [0.0, 1.0, 0.0, 0.0],
            [0.0, 0.0, 1.0, 0.0],
            [0.0, 0.0, 0.0, 1.0],
        ],
        "lean_integrity_score": 100,
    }


class TestProofGateLiveV270G91SarifCi(unittest.TestCase):
    def test_01_pure_ast_zero_call_and_lean_theorem_parity(self) -> None:
        audit = verify_pure_ast_zero_call(v270_g91_ci_release_6ring_gate_bps)
        self.assertTrue(audit["zero_co_names"])
        self.assertEqual(audit["co_names"], ())

        self.assertEqual(v270_g91_ci_release_6ring_gate_bps(True, 100, 100, 100, 100, 100), -37000)
        self.assertEqual(v270_g91_ci_release_6ring_gate_bps(False, 100, 100, 100, 100, 100), -37000)
        self.assertEqual(v270_g91_ci_release_6ring_gate_bps(None, 100, 100, 100, 100, 100), -33000)
        self.assertEqual(v270_g91_ci_release_6ring_gate_bps(_EvilInt(90), 90, 90, 90, 90, 90), -33000)
        self.assertEqual(v270_g91_ci_release_6ring_gate_bps(101, 100, 100, 100, 100, 100), -33000)
        self.assertEqual(v270_g91_ci_release_6ring_gate_bps(-1, 100, 100, 100, 100, 100), -33000)

        for idx in range(6):
            rings = [100] * 6
            rings[idx] = 59
            self.assertEqual(v270_g91_ci_release_6ring_gate_bps(*rings), -29500)

        self.assertEqual(v270_g91_ci_release_6ring_gate_bps(60, 60, 60, 60, 60, 60), 8000)
        self.assertEqual(
            v270_g91_ci_release_6ring_gate_bps(60, 60, 60, 60, 60, 60)
            - v270_g91_ci_release_6ring_gate_bps(59, 60, 60, 60, 60, 60),
            37500,
        )
        self.assertEqual(v270_g91_ci_release_6ring_gate_bps(80, 80, 80, 80, 80, 80), 36800)
        self.assertEqual(v270_g91_ci_release_6ring_gate_bps(100, 100, 100, 100, 100, 100), 75200)
        self.assertEqual(v270_g91_ci_release_6ring_gate_bps(98, 100, 96, 94, 95, 100), 69188)

    def test_02_property_based_500_supermodular_and_cyclic_invariants(self) -> None:
        rng = random.Random(20261130)
        for _ in range(500):
            vec = [rng.randint(60, 98) for _ in range(6)]
            base = v270_g91_ci_release_6ring_gate_bps(*vec)
            rot = vec[1:] + vec[:1]
            self.assertEqual(base, v270_g91_ci_release_6ring_gate_bps(*rot))

            v_p0 = list(vec)
            v_p0[0] += 1
            self.assertGreaterEqual(v270_g91_ci_release_6ring_gate_bps(*v_p0) - base, 200)

            for i in range(6):
                j = (i + 1) % 6
                vi = list(vec)
                vj = list(vec)
                vij = list(vec)
                vi[i] += 1
                vj[j] += 1
                vij[i] += 1
                vij[j] += 1
                hess = (
                    v270_g91_ci_release_6ring_gate_bps(*vij)
                    + base
                    - v270_g91_ci_release_6ring_gate_bps(*vi)
                    - v270_g91_ci_release_6ring_gate_bps(*vj)
                )
                self.assertEqual(hess, 2)

    def test_03_g91_asgi_lifespan_http_dataclass_json_and_hostile_rejections(self) -> None:
        lifespan_msgs = [
            {"type": "lifespan.startup"},
            {"type": "lifespan.shutdown"},
        ]
        sent_life: List[Dict[str, Any]] = []

        async def _recv_life() -> Dict[str, Any]:
            return lifespan_msgs.pop(0)

        async def _send_life(ev: Dict[str, Any]) -> None:
            sent_life.append(ev)

        asyncio.run(g91_asgi_app({"type": "lifespan"}, _recv_life, _send_life))
        self.assertEqual(
            [e["type"] for e in sent_life],
            ["lifespan.startup.complete", "lifespan.shutdown.complete"],
        )

        st_h, _, raw_h = _run_asgi_sync(g91_asgi_app, "GET", "/v1/health/g91")
        self.assertEqual(st_h, 200)
        self.assertNotIn(36, raw_h)
        self.assertTrue(json.loads(raw_h.decode())["pure_ast_audit"]["zero_co_names"])

        st_r, _, raw_r = _run_asgi_sync(g91_asgi_app, "GET", "/v1/audit/g91/rules")
        self.assertEqual(st_r, 200)
        self.assertEqual(json.loads(raw_r.decode())["rule_count"], len(G91_SARIF_RULES))

        clean_bytes = canonical_jcs_bytes(_clean_g91_payload())
        st_ok, hdr_ok, raw_ok = _run_asgi_sync(
            g91_asgi_app,
            "POST",
            "/v1/audit/g91",
            headers=[(b"content-type", b"application/json")],
            body=clean_bytes,
        )
        self.assertEqual(st_ok, 200)
        self.assertNotIn(36, raw_ok)
        parsed_ok = json.loads(raw_ok.decode())
        self.assertTrue(parsed_ok["accepted"])
        self.assertEqual(hdr_ok["x-proofgate-gate"], "G91")
        self.assertEqual(len(parsed_ok["jcs_receipt_sha256"]), 64)

        st_qs, hdr_qs, raw_qs = _run_asgi_sync(
            g91_asgi_app,
            "POST",
            "/v1/audit/g91",
            query_string="format=sarif",
            headers=[(b"content-type", b"application/json")],
            body=clean_bytes,
        )
        self.assertEqual(st_qs, 200)
        self.assertIn("application/sarif+json", hdr_qs["content-type"])
        sarif_qs = json.loads(raw_qs.decode())
        self.assertEqual(sarif_qs["version"], "2.1.0")
        self.assertTrue(check_github_sarif_v210_limits(sarif_qs)["admissible"])

        st_415, _, _ = _run_asgi_sync(g91_asgi_app, "POST", "/v1/audit/g91", body=clean_bytes)
        self.assertEqual(st_415, 415)

        st_dup, _, _ = _run_asgi_sync(
            g91_asgi_app,
            "POST",
            "/v1/audit/g91",
            headers=[(b"content-type", b"application/json")],
            body=b'{"a":1,"a":2}',
        )
        self.assertEqual(st_dup, 400)

        bad_bool = _clean_g91_payload()
        bad_bool["admitted_requests"] = True
        st_b, _ = evaluate_g91_payload(bad_bool)
        self.assertEqual(st_b, 422)

        st_c36, _, _ = _run_asgi_sync(g91_asgi_app, "GET", "/v1/health/g91", query_string="q=%24")
        self.assertEqual(st_c36, 422)

        _ = build_g91_fastapi_router()

    def test_04_live_threaded_http_server_and_cli_exit_codes(self) -> None:
        srv = ThreadingHTTPServer(("127.0.0.1", 0), ProofGateG91HTTPHandler)
        port = srv.server_address[1]
        th = threading.Thread(target=srv.serve_forever, daemon=True)
        th.start()
        try:
            base = f"http://127.0.0.1:{port}"
            with urllib.request.urlopen(f"{base}/v1/health/g91", timeout=5) as resp:
                self.assertEqual(resp.status, 200)
                self.assertEqual(json.loads(resp.read().decode())["gate"], "ProofGate-G91")

            req = urllib.request.Request(
                f"{base}/v1/audit/g91/sarif",
                data=canonical_jcs_bytes(_clean_g91_payload()),
                method="POST",
                headers={"Content-Type": "application/json"},
            )
            with urllib.request.urlopen(req, timeout=5) as resp2:
                self.assertEqual(resp2.status, 200)
                sarif_doc = json.loads(resp2.read().decode())
                self.assertEqual(sarif_doc["version"], "2.1.0")
        finally:
            srv.shutdown()
            srv.server_close()

        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            b_clean = tmp_dir / "clean.json"
            s_clean = tmp_dir / "clean.sarif"
            r_clean = tmp_dir / "clean_receipt.json"
            b_clean.write_bytes(canonical_jcs_bytes(_clean_g91_payload()))
            rc_ok = run_g91_sarif_cli(["--bundle", str(b_clean), "--sarif-out", str(s_clean), "--receipt-out", str(r_clean)])
            self.assertEqual(rc_ok, 0)
            self.assertTrue(s_clean.is_file())
            self.assertTrue(r_clean.is_file())

            bad_payload = _clean_g91_payload()
            bad_payload["declared_target"] = "allen_bradley_cip"
            b_bad = tmp_dir / "bad.json"
            b_bad.write_bytes(canonical_jcs_bytes(bad_payload))
            rc_block = run_g91_sarif_cli(["--bundle", str(b_bad), "--sarif-out", str(tmp_dir / "bad.sarif")])
            self.assertEqual(rc_block, 1)

    def test_05_ci_sarif_bridge_peer_syntax_trap_merkle_and_limits(self) -> None:
        self.assertNotEqual(rfc6962_leaf_hash(b"abc"), rfc6962_node_hash("00" * 32, "11" * 32))
        cert = build_rfc6962_merkle_certificate([("p1", b"one"), ("p2", b"two"), ("p3", b"three")])
        self.assertEqual(cert["leaf_count"], 3)
        self.assertEqual(len(cert["merkle_root_sha256"]), 64)

        outcome = run_v270_g91_ci_regression_suite()
        receipt = outcome["receipt"]
        sarif_doc = outcome["sarif"]
        self.assertEqual(receipt["release_decision"], "ALLOW")
        self.assertEqual(receipt["ci_release_bps"], 75200)
        self.assertTrue(check_github_sarif_v210_limits(sarif_doc)["admissible"])
        self.assertEqual(len(sarif_doc["runs"][0]["results"]), 0)

        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            broken_py = tmp_dir / "broken_peer_router.py"
            broken_py.write_text(
                "import re\npat = re.compile(r'(?m)^\\s*(namespace|end)\\s+([A-Za-z_][A-Za-z0-9_'.]*)')\n",
                encoding="utf-8",
            )
            syn_audit = audit_peer_files_syntax_and_kural3([broken_py], repo_root=tmp_dir)
            self.assertFalse(syn_audit["passed"])
            self.assertEqual(syn_audit["findings"][0]["ruleId"], "PG-V270-CI-R001")
            self.assertEqual(syn_audit["findings"][0]["line"], 2)

            sarif_out = tmp_dir / "ci.sarif"
            rec_out = tmp_dir / "ci_receipt.json"
            sum_out = tmp_dir / "summary.md"
            gh_out = tmp_dir / "gh_out.txt"
            rc_clean = run_ci_bridge_cli(
                [
                    "--sarif-out",
                    str(sarif_out),
                    "--receipt-out",
                    str(rec_out),
                    "--summary-out",
                    str(sum_out),
                    "--github-output",
                    str(gh_out),
                ]
            )
            self.assertEqual(rc_clean, 0)
            self.assertIn("ALLOW", gh_out.read_text(encoding="utf-8"))
            self.assertEqual(sarif_out.read_bytes().count(36), 0)

            rc_broken = run_ci_bridge_cli(
                [
                    "--sarif-out",
                    str(tmp_dir / "broken.sarif"),
                    "--receipt-out",
                    str(tmp_dir / "broken_rec.json"),
                    "--peer-file",
                    str(broken_py),
                ]
            )
            self.assertEqual(rc_broken, 1)
            broken_sarif = json.loads((tmp_dir / "broken.sarif").read_text(encoding="utf-8"))
            self.assertEqual(broken_sarif["runs"][0]["results"][0]["ruleId"], "PG-V270-CI-R001")

    def test_06_kural3_zero_chr36_across_all_job1_artifacts(self) -> None:
        root = Path(__file__).resolve().parent.parent
        targets = [
            root / "proofgate" / "g91_proteus_reforge_adaptr4j_router.py",
            root / "proofgate" / "live_v270_g91_ci_sarif_bridge.py",
            root / "formal" / "ProofGateLiveV270G91SarifCiSoundness.lean",
            root / "deploy" / "proofgate_live_v270_g91_sarif_ci.yml",
            Path(__file__).resolve(),
        ]
        for p in targets:
            if p.is_file():
                self.assertEqual(p.read_bytes().count(36), 0, f"chr(36) found in {p}")


if __name__ == "__main__":
    unittest.main()
