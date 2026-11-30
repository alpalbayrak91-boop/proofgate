"""Tests for ProofGate-Live /v2/decl-axiom-parity ASGI 3.0 + FastAPI SARIF router (IS-AMAHOKA-94CC33)."""
from __future__ import annotations

import asyncio
import json
from pathlib import Path
from typing import Any, Dict, List, Tuple
import unittest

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


def test_health_endpoint_ok() -> None:
    status, headers, raw = _run_asgi("GET", ENDPOINT_HEALTH)
    assert status == 200
    assert headers["x-proofgate-gate"] == "DeclAxiomParity-v4.0.0"
    data = json.loads(raw.decode("utf-8"))
    assert data["status"] == "ok"
    assert data["self_test_passed"] is True
    assert data["self_test_checks"] == 18
    assert data["d1_to_d16_closed"] is True
    assert data["module_version"] == MODULE_VERSION_DECL_AXIOM_PARITY
    assert data["chr36_count"] == 0


def test_audit_endpoint_clean_accept_envelope() -> None:
    src, stdout = _clean_lean_and_stdout()
    payload = {
        "lean_source": src,
        "print_axioms_stdout": stdout,
        "expected_theorem_count": 2,
        "artifact_uri": "formal/Demo.lean",
    }
    status, headers, raw = _run_asgi("POST", ENDPOINT_AUDIT, json.dumps(payload).encode("utf-8"))
    assert status == 200
    assert "application/json" in headers["content-type"]
    assert chr(36) not in raw.decode("utf-8")
    data = json.loads(raw.decode("utf-8"))
    assert data["result"]["verdict"] == "ACCEPT"
    assert data["result"]["passed"] is True
    assert data["result"]["score_bps"] == 20000
    assert data["result"]["coverage_bps"] == 10000
    assert data["sarif"]["version"] == "2.1.0"
    assert data["sarif"]["runs"][0]["results"] == []
    assert data["chr36_count"] == 0


def test_audit_endpoint_raw_sarif_response_format() -> None:
    src, stdout = _clean_lean_and_stdout()
    payload = {
        "lean_source": src,
        "print_axioms_stdout": stdout,
        "expected_theorem_count": 2,
        "response_format": "sarif",
    }
    status, headers, raw = _run_asgi("POST", ENDPOINT_AUDIT, json.dumps(payload).encode("utf-8"))
    assert status == 200
    assert "application/sarif+json" in headers["content-type"]
    sarif = json.loads(raw.decode("utf-8"))
    assert sarif["version"] == "2.1.0"
    assert sarif["runs"][0]["properties"]["verdict"] == "ACCEPT"


def test_audit_endpoint_real_24_theorem_soundness_file() -> None:
    assert LEAN_SOUNDNESS_PATH.is_file()
    src = LEAN_SOUNDNESS_PATH.read_text(encoding="utf-8")
    from proofgate.decl_axiom_parity_gate import extract_declared_theorem_fqns, strip_lean_comments_and_strings

    code_only, _ = strip_lean_comments_and_strings(src)
    fqns, _ = extract_declared_theorem_fqns(code_only)
    assert len(fqns) == 24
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
    assert status == 200
    assert data["result"]["verdict"] == "ACCEPT"
    assert data["result"]["actual_theorem_count"] == 24
    assert data["result"]["matched_receipt_count"] == 24
    assert data["result"]["score_bps"] == 20000


def test_adversarial_bypasses_rejected_with_sarif() -> None:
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
        payload = {
            "lean_source": src,
            "print_axioms_stdout": stdout,
            "expected_theorem_count": expected_count,
            "artifact_uri": f"formal/{label}.lean",
        }
        status, _, raw = _run_asgi("POST", ENDPOINT_AUDIT, json.dumps(payload).encode("utf-8"))
        assert status == 200
        data = json.loads(raw.decode("utf-8"))
        assert data["result"]["verdict"] == "REJECT"
        assert data["result"]["passed"] is False
        assert len(data["sarif"]["runs"][0]["results"]) >= 1


def test_fail_closed_422_validation() -> None:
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
    for bad_payload in bad_payloads:
        status, data = evaluate_decl_axiom_parity_payload(bad_payload)
        assert status == 422
        assert "error" in data


def test_http_error_statuses_400_404_405_413() -> None:
    s400_a, _, _ = _run_asgi("POST", ENDPOINT_AUDIT, b"{not-json")
    assert s400_a == 400
    s400_b, _, _ = _run_asgi("POST", ENDPOINT_AUDIT, b"[1,2,3]")
    assert s400_b == 400
    s404, _, _ = _run_asgi("GET", "/v2/does-not-exist")
    assert s404 == 404
    s405_a, _, _ = _run_asgi("POST", ENDPOINT_HEALTH, b"{}")
    assert s405_a == 405
    s405_b, _, _ = _run_asgi("DELETE", ENDPOINT_AUDIT, b"")
    assert s405_b == 405
    s413, _, _ = _run_asgi("POST", ENDPOINT_AUDIT, b"x" * (MAX_BODY_BYTES + 1))
    assert s413 == 413


def test_zero_chr36_in_router_and_test_sources() -> None:
    assert chr(36) not in ROUTER_PATH.read_text(encoding="utf-8")
    assert chr(36) not in Path(__file__).read_text(encoding="utf-8")
    assert build_health_payload()["chr36_count"] == 0
    router = build_fastapi_router()
    assert router is None or hasattr(router, "routes")


class TestDeclAxiomParityLiveRouterUnittest(unittest.TestCase):
    def test_01_health_endpoint_ok(self) -> None:
        test_health_endpoint_ok()

    def test_02_audit_endpoint_clean_accept_envelope(self) -> None:
        test_audit_endpoint_clean_accept_envelope()

    def test_03_audit_endpoint_raw_sarif_response_format(self) -> None:
        test_audit_endpoint_raw_sarif_response_format()

    def test_04_audit_endpoint_real_24_theorem_soundness_file(self) -> None:
        test_audit_endpoint_real_24_theorem_soundness_file()

    def test_05_adversarial_bypasses_rejected_with_sarif(self) -> None:
        test_adversarial_bypasses_rejected_with_sarif()

    def test_06_fail_closed_422_validation(self) -> None:
        test_fail_closed_422_validation()

    def test_07_http_error_statuses_400_404_405_413(self) -> None:
        test_http_error_statuses_400_404_405_413()

    def test_08_zero_chr36_in_router_and_test_sources(self) -> None:
        test_zero_chr36_in_router_and_test_sources()


if __name__ == "__main__":
    unittest.main()
