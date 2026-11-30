#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Hermetic unittest/pytest suite for ProofGate-Live v2.7.0 Bartleby-SpecGuard Unified Router.

Package: SAAT-fsporkulubu9-202611300135
Work Item: IS-K4-PGLIVE-V270-BARTLEBY-SPECGUARD-CLOUDRUN-20261130
Policy: Zero ASCII-36 bytes (USD only), zero warnings under `python3 -W error`.
"""
from __future__ import annotations

import asyncio
from http.server import ThreadingHTTPServer
import json
from pathlib import Path
import threading
from typing import Any, Dict, List, Tuple
import unittest
import urllib.error
import urllib.request

from proofgate import live_v270_bartleby_specguard_unified_router as v270


class EvilInt(int):
    """Hostile int subclass attempting to bypass strict int checks."""


def _run_asgi_call(
    app: Any,
    method: str,
    path: str,
    query: str = "",
    body: bytes = b"",
    headers: List[Tuple[bytes, bytes]] | None = None,
) -> Tuple[int, Dict[str, str], bytes]:
    hdrs = headers if headers is not None else [(b"content-type", b"application/json")]
    scope = {
        "type": "http",
        "method": method,
        "path": path,
        "query_string": query.encode("latin-1"),
        "headers": hdrs,
    }
    sent_events: List[Dict[str, Any]] = []
    received_once = False

    async def receive() -> Dict[str, Any]:
        nonlocal received_once
        if not received_once:
            received_once = True
            return {"type": "http.request", "body": body, "more_body": False}
        return {"type": "http.request", "body": b"", "more_body": False}

    async def send(event: Dict[str, Any]) -> None:
        sent_events.append(event)

    asyncio.run(app(scope, receive, send))
    start_ev = next(e for e in sent_events if e["type"] == "http.response.start")
    body_ev = next(e for e in sent_events if e["type"] == "http.response.body")
    out_hdrs = {k.decode("latin-1"): v.decode("latin-1") for k, v in start_ev["headers"]}
    return int(start_ev["status"]), out_hdrs, bytes(body_ev["body"])


class TestProofGateLiveV270BartlebyRouter(unittest.TestCase):
    def test_01_pure_ast_6ring_gate_co_names_and_lean_parity(self) -> None:
        fn = v270.proofgate_live_v270_bartleby_6ring_gate_bps
        self.assertEqual(fn.__code__.co_names, ())
        # Bool sentinel (-35000 bps)
        self.assertEqual(fn(True, 80, 80, 80, 80, 80), -35000)
        self.assertEqual(fn(80, False, 80, 80, 80, 80), -35000)
        # Non-int / EvilInt / OOD sentinel (-31000 bps)
        self.assertEqual(fn(80.0, 80, 80, 80, 80, 80), -31000)
        self.assertEqual(fn("80", 80, 80, 80, 80, 80), -31000)
        self.assertEqual(fn(None, 80, 80, 80, 80, 80), -31000)
        self.assertEqual(fn(EvilInt(80), 80, 80, 80, 80, 80), -31000)
        self.assertEqual(fn(-1, 80, 80, 80, 80, 80), -31000)
        self.assertEqual(fn(101, 80, 80, 80, 80, 80), -31000)
        # Bartleby survival floor < 60 (-28500 bps)
        self.assertEqual(fn(0, 100, 100, 100, 100, 100), -28500)
        self.assertEqual(fn(59, 100, 100, 100, 100, 100), -28500)
        # Exact Lean 4.36.0 anchors
        self.assertEqual(fn(60, 60, 60, 60, 60, 60), 6600)
        self.assertEqual(fn(60, 60, 60, 60, 60, 60) - fn(59, 60, 60, 60, 60, 60), 35100)
        self.assertEqual(fn(80, 80, 80, 80, 80, 80), 41640)
        self.assertEqual(fn(100, 100, 100, 100, 100, 100), 86280)
        self.assertEqual(fn(98, 100, 96, 95, 97, 99), 80180)

    def test_02_6ring_monotonicity_and_cyclic_hessian_plus2(self) -> None:
        fn = v270.proofgate_live_v270_bartleby_6ring_gate_bps
        base_vec = [64, 72, 81, 69, 90, 77]
        for coord in range(6):
            nxt = list(base_vec)
            nxt[coord] += 1
            self.assertGreaterEqual(fn(*nxt) - fn(*base_vec), 252)
        for edge in range(6):
            j = (edge + 1) % 6
            v00 = list(base_vec)
            v10 = list(base_vec)
            v01 = list(base_vec)
            v11 = list(base_vec)
            v10[edge] += 1
            v01[j] += 1
            v11[edge] += 1
            v11[j] += 1
            hess = fn(*v11) - fn(*v10) - fn(*v01) + fn(*v00)
            self.assertEqual(hess, 2)

    def test_03_ce1_to_ce4_flow_sensitive_ast_closures_and_zero_fpr(self) -> None:
        clean_lean = "theorem t : True := trivial"
        # CE1: post-allocation overwrite escaped v2.6.0
        ce1 = v270.evaluate_trilogy6_v270_bundle(
            {
                "python_source": "def f():\n    n = 1 << 25\n    x = [0] * n\n    n = 1\n    return len(x)\n",
                "lean_source": clean_lean,
            }
        )
        self.assertEqual(ce1["verdict"], "REJECT")
        self.assertLess(ce1["gate_6ring_bps"], 0)

        # Safe pre-allocation rebind must NOT false-positive
        safe_rebind = v270.evaluate_trilogy6_v270_bundle(
            {
                "python_source": "def f(k: int) -> int:\n    n = 1 << 25\n    n = 8\n    x = [0] * n\n    return len(x) + k\n",
                "lean_source": clean_lean,
            }
        )
        self.assertEqual(safe_rebind["verdict"], "ACCEPT")
        self.assertEqual(safe_rebind["gate_6ring_bps"], 67720)

        # CE2: post-pow None overwrite escaped v2.6.0
        ce2 = v270.evaluate_trilogy6_v270_bundle(
            {
                "python_source": "def f():\n    m = None\n    y = pow(2, 10000000, m)\n    m = 5\n    return y\n",
                "lean_source": clean_lean,
            }
        )
        self.assertEqual(ce2["verdict"], "REJECT")

        # Safe modular pow after rebinding None -> prime modulus
        safe_modpow = v270.evaluate_trilogy6_v270_bundle(
            {
                "python_source": "def f(a: int) -> int:\n    m = None\n    m = 998244353\n    return pow(2, 10000000, m) + a\n",
                "lean_source": clean_lean,
            }
        )
        self.assertEqual(safe_modpow["verdict"], "ACCEPT")

        # CE3: ast.AugAssign `n <<= 25` escaped v2.6.0
        ce3 = v270.evaluate_trilogy6_v270_bundle(
            {
                "python_source": "def f():\n    n = 1\n    n <<= 25\n    return [0] * n\n",
                "lean_source": clean_lean,
            }
        )
        self.assertEqual(ce3["verdict"], "REJECT")

        # CE4: ast.Starred tuple unpacking `a, *mid, n = ...` escaped v2.6.0
        ce4 = v270.evaluate_trilogy6_v270_bundle(
            {
                "python_source": "def f():\n    a, *mid, n = 0, 1, 2, 1 << 25\n    return [0] * n\n",
                "lean_source": clean_lean,
            }
        )
        self.assertEqual(ce4["verdict"], "REJECT")

    def test_04_ce6_to_ce8_lean_decide_native_and_inv10_transitive_taint(self) -> None:
        clean_py = "def f(x: int) -> int:\n    return x + 1\n"
        for bad_lean in (
            "theorem cheat : False := by decide +native",
            "theorem cheat : False := by decide (config := { native := true })",
            "theorem cheat : True := Foo._native.decide.ax_1",
            "theorem cheat : False := by/-glued-/decide +native",
        ):
            res = v270.evaluate_trilogy6_v270_bundle({"python_source": clean_py, "lean_source": bad_lean})
            self.assertEqual(res["verdict"], "REJECT", msg=bad_lean)
            self.assertLess(res["gate_6ring_bps"], 0)

        # INV-10 2-hop transitive helper taint under target_theorem
        two_hop_src = (
            "private lemma secret_helper : False := by decide +native\n"
            "theorem public_claim : False := secret_helper\n"
        )
        f_inv10 = v270.op_lean436_decide_native_inv10_scanner(two_hop_src, target_theorem="public_claim")
        codes = {item["code"] for item in f_inv10}
        self.assertIn("REJECT_INV10_TRANSITIVE_AXIOM_TAINT", codes)

        # Comment mentioning `by decide +native` must NOT false-positive
        comment_only = "-- do not use by decide +native here\ntheorem sound_thm : True := trivial\n"
        res_ok = v270.evaluate_trilogy6_v270_bundle({"python_source": clean_py, "lean_source": comment_only})
        self.assertEqual(res_ok["verdict"], "ACCEPT")

    def test_05_ce9_to_ce13_ohsf_specguard_briar_sarif_asgi_and_http(self) -> None:
        app = v270.ProofGateLiveV270UnifiedASGIApp()
        # CE9..CE11: OHSF-eBH malformed payloads must return HTTP 422, never HTTP 500
        for bad_ohsf in (
            {"candidates": [{}], "calibration_scores": [0.1, 0.2]},
            {"candidates": [{"id": "c1", "score": 0.9}], "calibration_scores": [0.1, 0.2], "delayed_feedback": "bad"},
            {"candidates": [{"id": "c1", "score": 0.9}], "calibration_groups": {"0": [{}]}},
        ):
            st, hdrs, raw = _run_asgi_call(app, "POST", "/v2/audit/ohsf-ebh", body=json.dumps(bad_ohsf).encode())
            self.assertEqual(st, 422)
            doc = json.loads(raw.decode())
            self.assertEqual(doc["code"], "REJECT_OHSF_SCHEMA_422")

        # CE12: SpecGuard v1.2 health & audit routes wired and active
        st_sg, _, raw_sg = _run_asgi_call(app, "GET", "/v2/audit/specguard-preexec/health", headers=[])
        self.assertEqual(st_sg, 200)
        self.assertEqual(json.loads(raw_sg.decode())["status"], "ok")

        # CE13: BRIAR SARIF returns application/sarif+json and rejects boolean node_id
        st_br, hdr_br, raw_br = _run_asgi_call(
            app,
            "POST",
            "/v2/audit/briar-rts/sarif",
            body=json.dumps({"preset": "residual_iai_8op_showcase"}).encode(),
        )
        self.assertEqual(st_br, 200)
        self.assertTrue(hdr_br["content-type"].startswith("application/sarif+json"))
        self.assertIn("runs", json.loads(raw_br.decode()))

        st_br_bad, _, _ = _run_asgi_call(
            app,
            "POST",
            "/v2/audit/briar-rts",
            body=json.dumps({"nodes": [{"node_id": True}]}).encode(),
        )
        self.assertEqual(st_br_bad, 422)

        # Double-encoded ASCII-36 URI rejected fail-closed
        st_36, _, _ = _run_asgi_call(app, "GET", "/v2/audit/bartleby-aat-vendi/health", query="q=%2524", headers=[])
        self.assertEqual(st_36, 422)

    def test_06_ce14_bartleby_k_plus_1_refusal_and_12op_vendi_showcase(self) -> None:
        app = v270.ProofGateLiveV270UnifiedASGIApp()
        # CE14: All candidates breach floor -> ABSTAIN_BARTLEBY_FLOOR (422) instead of lesser evil
        destructive_pool = {
            "aspiration_floor": [60, 60, 60, 60, 60, 60],
            "candidates": [
                {"candidate_id": "unsafe_high_sum_a", "rubric_raw": [98, 45, 95, 95, 95, 95], "p_value": "0.005"},
                {"candidate_id": "unsafe_high_sum_b", "rubric_raw": [35, 99, 96, 96, 96, 96], "p_value": "0.005"},
            ],
        }
        st_ab, _, raw_ab = _run_asgi_call(
            app, "POST", "/v2/audit/bartleby-aat-vendi", body=json.dumps(destructive_pool).encode()
        )
        self.assertEqual(st_ab, 422)
        doc_ab = json.loads(raw_ab.decode())
        self.assertEqual(doc_ab["verdict"], "ABSTAIN_BARTLEBY_FLOOR")
        self.assertTrue(doc_ab["bartleby_k_plus_1_refusal"])
        self.assertTrue(doc_ab["closed_simplex_lesser_evil_prevented"])
        self.assertEqual(doc_ab["epistemic_firewall_max_l1_drift"], 0)
        self.assertEqual(doc_ab["selten_regime"], "RETREAT")

        # 12-operator KONU-4 benchmark: qVS_2 >= 3.0, clone VS_2 == 1.0, Closed e-BH == 12/12
        st_bm, _, raw_bm = _run_asgi_call(app, "POST", "/v2/audit/bartleby-aat-vendi/benchmark", body=b"{}")
        self.assertEqual(st_bm, 200)
        doc_bm = json.loads(raw_bm.decode())
        self.assertEqual(doc_bm["verdict"], "ACCEPT")
        self.assertEqual(doc_bm["epistemic_firewall_max_l1_drift"], 0)
        self.assertEqual(doc_bm["surviving_count"], 12)
        self.assertEqual(doc_bm["closed_ebh_selected_count"], 12)
        self.assertGreaterEqual(doc_bm["vendi_vs1"], 7.5)
        self.assertGreaterEqual(doc_bm["vendi_qvs2"], 6.0)
        self.assertAlmostEqual(doc_bm["padded_clone_vs2"], 1.0, places=5)

    def test_07_live_threaded_http_server_and_zero_chr36_audit(self) -> None:
        srv = ThreadingHTTPServer(("127.0.0.1", 0), v270.ProofGateUnifiedV270HTTPHandler)
        port = srv.server_address[1]
        th = threading.Thread(target=srv.serve_forever, daemon=True)
        th.start()
        try:
            base = f"http://127.0.0.1:{port}"
            with urllib.request.urlopen(f"{base}/v2/audit/health", timeout=5) as r:
                self.assertEqual(r.status, 200)
                h_body = r.read()
                self.assertNotIn(36, h_body)
                self.assertEqual(json.loads(h_body.decode())["router_version"], "2.7.0")

            req = urllib.request.Request(
                f"{base}/v1/audit/trilogy6-core-v21",
                data=json.dumps(
                    {
                        "python_source": "def f():\n    n = 1 << 25\n    x = [0] * n\n    n = 1\n    return len(x)\n",
                        "lean_source": "theorem t : True := trivial",
                    }
                ).encode(),
                method="POST",
                headers={"Content-Type": "application/json"},
            )
            with self.assertRaises(urllib.error.HTTPError) as ctx:
                urllib.request.urlopen(req, timeout=5)
            self.assertEqual(ctx.exception.code, 422)
            err_bytes = ctx.exception.read()
            self.assertNotIn(36, err_bytes)
        finally:
            srv.shutdown()
            srv.server_close()

        # Verify zero ASCII-36 across all newly authored source & Lean files
        repo_root = Path(v270.__file__).resolve().parent.parent
        for rel in (
            "proofgate/live_v270_bartleby_specguard_unified_router.py",
            "proofgate/cloudrun_v270_adapter.py",
            "formal/ProofGateLiveV270BartlebySpecGuardSoundness.lean",
        ):
            p = repo_root / rel
            if p.is_file():
                raw_b = p.read_bytes()
                self.assertEqual(raw_b.count(36), 0, msg=f"ASCII-36 found in {rel}")


if __name__ == "__main__":
    unittest.main()
