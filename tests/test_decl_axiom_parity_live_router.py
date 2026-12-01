# SPDX-License-Identifier: MIT
"""Unittest suite for ProofGate-Live /v2/decl-axiom-parity ASGI 3.0 + FastAPI + Unified v2.7.0 Router."""
from __future__ import annotations

import asyncio
import json
from pathlib import Path
from typing import Any, Dict, List, Tuple
import unittest

from proofgate import live_v270_bartleby_specguard_unified_router as v270
from proofgate.decl_axiom_parity_gate import (
    extract_declared_theorem_fqns,
    strip_lean_comments_and_strings,
)
from proofgate.decl_axiom_parity_live_router import (
    ENDPOINT_AUDIT,
    ENDPOINT_HEALTH,
    MAX_BODY_BYTES,
    MODULE_VERSION_DECL_AXIOM_PARITY,
    build_fastapi_router,
    build_health_payload,
    decl_axiom_parity_asgi_app,
    evaluate_decl_axiom_parity_payload,
)

REPO_ROOT = Path(__file__).resolve().parents[1]
LEAN_SOUNDNESS_PATH = REPO_ROOT / "formal" / "ProofGateDeclAxiomParitySoundness.lean"
ROUTER_PATH = REPO_ROOT / "proofgate" / "decl_axiom_parity_live_router.py"


def _run_asgi(
    method: str,
    path: str,
    body: bytes = b"",
) -> Tuple[int, Dict[str, str], bytes]:
    sent: List[Dict[str, Any]] = []
    delivered = False

    async def receive() -> Dict[str, Any]:
        nonlocal delivered
        if not delivered:
            delivered = True
            return {"type": "http.request", "body": body, "more_body": False}
        return {"type": "http.request", "body": b"", "more_body": False}

    async def send(msg: Dict[str, Any]) -> None:
        sent.append(msg)

    scope = {"type": "http", "method": method, "path": path}
    asyncio.run(decl_axiom_parity_asgi_app(scope, receive, send))
    start = next(m for m in sent if m["type"] == "http.response.start")
    raw = b"".join(m.get("body", b"") for m in sent if m["type"] == "http.response.body")
    headers = {k.decode("latin-1").lower(): v.decode("latin-1") for k, v in start["headers"]}
    return int(start["status"]), headers, raw


def _clean_lean_and_stdout() -> Tuple[str, str]:
    src = (
        "namespace Demo\n"
        "theorem t1 : True := trivial\n"
        "theorem t2 : 1 + 1 = 2 := rfl\n"
        "end Demo\n"
    )
    stdout = (
        "'Demo.t1' does not depend on any axioms\n"
        "'Demo.t2' does not depend on any axioms\n"
    )
    return src, stdout


class TestDeclAxiomParityLiveRouter(unittest.TestCase):
    def test_health_endpoint_ok(self) -> None:
        status, headers, raw = _run_asgi("GET", ENDPOINT_HEALTH)
        self.assertEqual(status, 200)
        self.assertEqual(headers["x-proofgate-gate"], "DeclAxiomParity-v4.0.0")
        data = json.loads(raw.decode("utf-8"))
        self.assertEqual(data["status"], "ok")
        self.assertIs(data["self_test_passed"], True)
        self.assertEqual(data["self_test_checks"], 18)
        self.assertIs(data["d1_to_d16_closed"], True)
        self.assertEqual(data["module_version"], MODULE_VERSION_DECL_AXIOM_PARITY)
        self.assertEqual(data["chr36_count"], 0)

    def test_audit_endpoint_clean_accept_envelope(self) -> None:
        src, stdout = _clean_lean_and_stdout()
        payload = {
            "lean_source": src,
            "print_axioms_stdout": stdout,
            "expected_theorem_count": 2,
            "artifact_uri": "formal/Demo.lean",
        }
        status, headers, raw = _run_asgi("POST", ENDPOINT_AUDIT, json.dumps(payload).encode("utf-8"))
        self.assertEqual(status, 200)
        self.assertIn("application/json", headers["content-type"])
        self.assertNotIn(chr(36), raw.decode("utf-8"))
        data = json.loads(raw.decode("utf-8"))
        self.assertEqual(data["result"]["verdict"], "ACCEPT")
        self.assertIs(data["result"]["passed"], True)
        self.assertEqual(data["result"]["score_bps"], 20000)
        self.assertEqual(data["result"]["coverage_bps"], 10000)
        self.assertEqual(data["sarif"]["version"], "2.1.0")
        self.assertEqual(data["sarif"]["runs"][0]["results"], [])
        self.assertEqual(data["chr36_count"], 0)

    def test_audit_endpoint_raw_sarif_response_format(self) -> None:
        src, stdout = _clean_lean_and_stdout()
        payload = {
            "lean_source": src,
            "print_axioms_stdout": stdout,
            "expected_theorem_count": 2,
            "response_format": "sarif",
        }
        status, headers, raw = _run_asgi("POST", ENDPOINT_AUDIT, json.dumps(payload).encode("utf-8"))
        self.assertEqual(status, 200)
        self.assertIn("application/sarif+json", headers["content-type"])
        sarif = json.loads(raw.decode("utf-8"))
        self.assertEqual(sarif["version"], "2.1.0")
        self.assertEqual(sarif["runs"][0]["properties"]["verdict"], "ACCEPT")

    def test_audit_endpoint_real_24_theorem_soundness_file(self) -> None:
        self.assertTrue(LEAN_SOUNDNESS_PATH.is_file())
        src = LEAN_SOUNDNESS_PATH.read_text(encoding="utf-8")
        code_only, _ = strip_lean_comments_and_strings(src)
        fqns, _ = extract_declared_theorem_fqns(code_only)
        self.assertEqual(len(fqns), 24)
        stdout = "\n".join(
            f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            for name in fqns
        )
        status, data = evaluate_decl_axiom_parity_payload(
            {
                "lean_source": src,
                "print_axioms_stdout": stdout,
                "expected_theorem_count": 24,
                "allow_classical": True,
            }
        )
        self.assertEqual(status, 200)
        self.assertEqual(data["result"]["verdict"], "ACCEPT")
        self.assertEqual(data["result"]["actual_theorem_count"], 24)
        self.assertEqual(data["result"]["matched_receipt_count"], 24)
        self.assertEqual(data["result"]["score_bps"], 20000)

    def test_adversarial_bypasses_rejected_with_sarif(self) -> None:
        cases = [
            (
                "sorryAx_taint",
                "namespace D\ntheorem t1 : True := trivial\nend D\n",
                "'D.t1' depends on axioms: [sorryAx]\n",
                1,
            ),
            (
                "d4_wae_false",
                "set_option warningAsError false\nnamespace D\ntheorem t1 : True := trivial\nend D\n",
                "'D.t1' does not depend on any axioms\n",
                1,
            ),
            (
                "d11_file_line_col_sorry_warning",
                "namespace D\ntheorem t1 : True := trivial\nend D\n",
                "Foo.lean:2:8: warning: declaration uses 'sorry'\n'D.t1' does not depend on any axioms\n",
                1,
            ),
            (
                "d13_attribute_implemented_by",
                "attribute [implemented_by evil] foo\nnamespace D\ntheorem t1 : True := trivial\nend D\n",
                "'D.t1' does not depend on any axioms\n",
                1,
            ),
            (
                "d16_unanchored_spoof",
                "namespace D\ntheorem t1 : True := trivial\nend D\n",
                "\"'D.t1' does not depend on any axioms\" : String\n",
                1,
            ),
        ]
        for label, src, stdout, expected_count in cases:
            with self.subTest(label=label):
                payload = {
                    "lean_source": src,
                    "print_axioms_stdout": stdout,
                    "expected_theorem_count": expected_count,
                    "artifact_uri": f"formal/{label}.lean",
                }
                status, _, raw = _run_asgi("POST", ENDPOINT_AUDIT, json.dumps(payload).encode("utf-8"))
                self.assertEqual(status, 200)
                data = json.loads(raw.decode("utf-8"))
                self.assertEqual(data["result"]["verdict"], "REJECT")
                self.assertIs(data["result"]["passed"], False)
                self.assertGreaterEqual(len(data["sarif"]["runs"][0]["results"]), 1)

    def test_fail_closed_422_validation(self) -> None:
        bad_payloads: List[Dict[str, Any]] = [
            {"lean_source": "", "print_axioms_stdout": "", "expected_theorem_count": 1},
            {"lean_source": "theorem t : True := trivial", "print_axioms_stdout": 123, "expected_theorem_count": 1},
            {"lean_source": "theorem t : True := trivial", "print_axioms_stdout": "", "expected_theorem_count": True},
            {"lean_source": "theorem t : True := trivial", "print_axioms_stdout": "", "expected_theorem_count": 0},
            {"lean_source": "theorem t : True := trivial", "print_axioms_stdout": "", "expected_theorem_count": -3},
            {
                "lean_source": "theorem t : True := trivial",
                "print_axioms_stdout": "",
                "expected_theorem_count": 1,
                "allow_classical": 1,
            },
            {
                "lean_source": "theorem t : True := trivial",
                "print_axioms_stdout": "",
                "expected_theorem_count": 1,
                "artifact_uri": "../../etc/passwd",
            },
            {
                "lean_source": "theorem t : True := trivial",
                "print_axioms_stdout": "",
                "expected_theorem_count": 1,
                "response_format": "xml",
            },
        ]
        for idx, bad_payload in enumerate(bad_payloads):
            with self.subTest(case=idx):
                status, data = evaluate_decl_axiom_parity_payload(bad_payload)
                self.assertEqual(status, 422)
                self.assertIn("error", data)

    def test_http_error_statuses_400_404_405_413(self) -> None:
        s400_a, _, _ = _run_asgi("POST", ENDPOINT_AUDIT, b"{not-json")
        self.assertEqual(s400_a, 400)
        s400_b, _, _ = _run_asgi("POST", ENDPOINT_AUDIT, b"[1,2,3]")
        self.assertEqual(s400_b, 400)
        s404, _, _ = _run_asgi("GET", "/v2/does-not-exist")
        self.assertEqual(s404, 404)
        s405_a, _, _ = _run_asgi("POST", ENDPOINT_HEALTH, b"{}")
        self.assertEqual(s405_a, 405)
        s405_b, _, _ = _run_asgi("DELETE", ENDPOINT_AUDIT, b"")
        self.assertEqual(s405_b, 405)
        s413, _, _ = _run_asgi("POST", ENDPOINT_AUDIT, b"x" * (MAX_BODY_BYTES + 1))
        self.assertEqual(s413, 413)

    def test_zero_chr36_in_router_and_test_sources(self) -> None:
        self.assertNotIn(chr(36), ROUTER_PATH.read_text(encoding="utf-8"))
        self.assertNotIn(chr(36), Path(__file__).read_text(encoding="utf-8"))
        self.assertEqual(build_health_payload()["chr36_count"], 0)
        router = build_fastapi_router()
        self.assertTrue(router is None or hasattr(router, "routes"))

    def test_unified_v270_router_registration_and_dispatch(self) -> None:
        health = v270.build_v270_unified_health()
        self.assertIn(ENDPOINT_HEALTH, health["decl_axiom_parity_routes"])
        self.assertIn(ENDPOINT_AUDIT, health["decl_axiom_parity_routes"])

        st_h, hdrs_h, body_h = v270.handle_unified_v270_http("GET", ENDPOINT_HEALTH, {}, b"")
        self.assertEqual(st_h, 200)
        self.assertEqual(hdrs_h["X-ProofGate-Gate"], "DeclAxiomParity-v4.0.0")
        h_data = json.loads(body_h.decode("utf-8"))
        self.assertEqual(h_data["status"], "ok")
        self.assertIs(h_data["d1_to_d16_closed"], True)

        src, stdout = _clean_lean_and_stdout()
        req_body = json.dumps(
            {
                "lean_source": src,
                "print_axioms_stdout": stdout,
                "expected_theorem_count": 2,
                "artifact_uri": "formal/Demo.lean",
            }
        ).encode("utf-8")
        st_a, hdrs_a, body_a = v270.handle_unified_v270_http("POST", ENDPOINT_AUDIT, {}, req_body)
        self.assertEqual(st_a, 200)
        self.assertEqual(hdrs_a["X-ProofGate-Gate"], "DeclAxiomParity-v4.0.0")
        a_data = json.loads(body_a.decode("utf-8"))
        self.assertEqual(a_data["result"]["verdict"], "ACCEPT")
        self.assertEqual(a_data["chr36_count"], 0)

        st_405, _, _ = v270.handle_unified_v270_http("DELETE", ENDPOINT_AUDIT, {}, b"")
        self.assertEqual(st_405, 405)

    def test_cloudrun_v270_adapter_registers_decl_axiom_parity_routes(self) -> None:
        adapter_path = REPO_ROOT / "proofgate" / "cloudrun_v270_adapter.py"
        adapter_src = adapter_path.read_text(encoding="utf-8")
        self.assertIn("DECL_AXIOM_PARITY_POST_PATHS_V270", adapter_src)
        self.assertIn("DECL_AXIOM_PARITY_GET_PATHS_V270", adapter_src)
        self.assertNotIn(chr(36), adapter_src)
        from proofgate import live_v250_trilogy6_reforge_unified_router as _v250
        if _v250._V240_MOD is not None:
            from proofgate import cloudrun_v270_adapter as cr_v270
            self.assertTrue(cr_v270.should_intercept_v240_raw_post(ENDPOINT_AUDIT))
            self.assertTrue(cr_v270.should_intercept_v240_raw_post(ENDPOINT_HEALTH))
            res = cr_v270.dispatch_v240_cloudrun_get(ENDPOINT_HEALTH, {})
            self.assertIsNotNone(res)
            assert res is not None
            st, ct, raw = res
            self.assertEqual(st, 200)
            self.assertIn("application/json", ct)
            data = json.loads(raw.decode("utf-8"))
            self.assertEqual(data["status"], "ok")
            self.assertEqual(data["module_version"], MODULE_VERSION_DECL_AXIOM_PARITY)


if __name__ == "__main__":
    unittest.main()
