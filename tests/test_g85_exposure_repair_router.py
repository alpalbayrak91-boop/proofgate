# SPDX-License-Identifier: MIT
"""End-to-end tests for ProofGate-Live G85 /v2/audit/g85-exposure-repair router."""
from __future__ import annotations

import asyncio
import json

from proofgate.g85_exposure_repair_router import (
    MAX_HTTP_BODY_BYTES_G85,
    ProofGateG85ASGIApp,
    handle_g85_http,
    rfc6962_merkle_root_hex,
)


JSON_HDR = {"Content-Type": "application/json"}


def _sample_passing_payload() -> dict:
    return {
        "artifact_uri": "src/verified_ops.py",
        "max_exposure_micro": 10_000_000,
        "loopholes": [
            {
                "loophole_id": "L_RARE_PARSER",
                "description": "Rare parser corner case",
                "propensity_bps": 200,
                "judge_fpr_bps": 4000,
            },
            {
                "loophole_id": "L_ECHO",
                "description": "Fixture echo",
                "propensity_bps": 1000,
                "judge_fpr_bps": 500,
            },
        ],
        "counterfactual_audit": {
            "candidate_id": "valid_general",
            "visible_passed": 4,
            "visible_total": 4,
            "cf_passed": 6,
            "cf_total": 6,
        },
        "online_repair": {
            "repair_id": "REPAIR-G85-LIVE-01",
            "exploits_blocked": 3,
            "exploits_total": 3,
            "valid_preserved": 5,
            "valid_total": 5,
            "repair_source_text": "def strict_gate(fn): return proxy == 10000 and strict_cf == 10000",
        },
        "ast_candidates": {
            "query_source": "def f(xs):\n    s = 0\n    for v in xs:\n        if v > 0:\n            s += v\n    return s",
            "existing_sources": [
                "def f(xs):\n    s = 0\n    for v in xs:\n        if v > 0:\n            s += v\n    return s"
            ],
            "min_vendi_vs1_milli": 2500,
            "candidate_sources": [
                {"candidate_id": "c_sum_gen", "source": "def g(arr):\n    return sum(v for v in arr if v > 0)"},
                {"candidate_id": "c_gcd", "source": "def g(a, b):\n    while b != 0:\n        a, b = b, a % b\n    return a"},
                {"candidate_id": "c_comp", "source": "def g(xs):\n    return [v * v for v in xs if v % 2 == 0]"},
                {"candidate_id": "c_try", "source": "def g(d, k):\n    try:\n        return d[k]\n    except KeyError:\n        return -1"},
            ],
        },
    }


def test_g85_health_and_rules_endpoints() -> None:
    st_h, hdr_h, body_h = handle_g85_http("GET", "/v2/audit/g85-exposure-repair/health", {}, b"")
    assert st_h == 200
    assert hdr_h["X-Content-Type-Options"] == "nosniff"
    assert hdr_h["X-Frame-Options"] == "DENY"
    assert body_h.count(36) == 0
    h = json.loads(body_h)
    assert h["status"] == "ok"
    assert h["pure_ast_6ring_gate_witness"]["max_pass_bps"] == 68900
    assert h["pure_ast_6ring_gate_witness"]["lock80_bps"] == 32900
    assert h["pure_ast_6ring_gate_witness"]["co_names_empty"] is True
    assert len(h["merkle_root_sha256"]) == 64

    st_r, _, body_r = handle_g85_http("GET", "/v2/audit/g85-exposure-repair/rules", {}, b"")
    assert st_r == 200
    r = json.loads(body_r)
    assert r["rule_count"] == 6
    assert r["sarif_version"] == "2.1.0"
    assert r["column_kind"] == "utf16CodeUnits"


def test_g85_passing_audit_accept_and_merkle_seal() -> None:
    raw = json.dumps(_sample_passing_payload()).encode("utf-8")
    st, _, body = handle_g85_http("POST", "/v2/audit/g85-exposure-repair", JSON_HDR, raw)
    assert st == 200
    assert body.count(36) == 0
    out = json.loads(body)
    assert out["verdict"] == "ACCEPT"
    assert out["passed"] is True
    assert out["gate_score_bps"] == 68900
    assert out["vendi_scores"]["vs1"] >= 2.5
    assert out["findings_count"] == 0
    assert out["online_repair_certificate"]["accepted"] is True
    assert len(out["merkle_root_sha256"]) == 64


def test_g85_hack_and_stub_rejection_json_and_sarif() -> None:
    payload = _sample_passing_payload()
    payload["counterfactual_audit"] = {
        "candidate_id": "hack_hardcoded",
        "visible_passed": 4,
        "visible_total": 4,
        "cf_passed": 1,
        "cf_total": 4,
    }
    payload["online_repair"]["exploits_blocked"] = 2
    payload["ast_candidates"]["candidate_sources"].append(
        {"candidate_id": "stub_mirage", "source": "def g(x):\n    pass"}
    )
    raw = json.dumps(payload).encode("utf-8")

    # Default fail_on_findings=true -> HTTP 422
    st, _, body = handle_g85_http("POST", "/v2/audit/g85-exposure-repair", JSON_HDR, raw)
    assert st == 422
    out = json.loads(body)
    assert out["verdict"] == "REJECT"
    assert out["counterfactual_audit"]["optimism_gap_bps"] == 10000
    assert out["counterfactual_audit"]["hack_detected"] is True
    assert out["online_repair_certificate"]["accepted"] is False
    assert "stub_mirage" in out["stub_rejected_ids"]
    assert out["gate_score_bps"] == -29000
    rule_ids = {f["rule_id"] for f in out["findings"]}
    assert {"PG-G85-R02", "PG-G85-R03", "PG-G85-R04", "PG-G85-R06"}.issubset(rule_ids)

    # SARIF endpoint with fail_on_findings=false -> HTTP 200 + SARIF v2.1.0
    st_s, hdr_s, body_s = handle_g85_http(
        "POST", "/v2/audit/g85-exposure-repair/sarif?fail_on_findings=false", JSON_HDR, raw
    )
    assert st_s == 200
    assert hdr_s["Content-Type"] == "application/sarif+json; charset=utf-8"
    sarif = json.loads(body_s)
    assert sarif["version"] == "2.1.0"
    assert sarif["runs"][0]["columnKind"] == "utf16CodeUnits"
    assert len(sarif["runs"][0]["results"]) >= 4


def test_g85_fail_closed_security_guards() -> None:
    # 1. Duplicate JSON key -> 422
    st, _, b = handle_g85_http(
        "POST", "/v2/audit/g85-exposure-repair", JSON_HDR, b'{"artifact_uri":"a.py","artifact_uri":"b.py"}'
    )
    assert st == 422 and json.loads(b)["code"] == "REJECT_RFC8259_STRICT_JSON"

    # 2. NaN constant -> 422
    st, _, b = handle_g85_http(
        "POST", "/v2/audit/g85-exposure-repair", JSON_HDR, b'{"max_exposure_micro": NaN}'
    )
    assert st == 422 and json.loads(b)["code"] == "REJECT_RFC8259_STRICT_JSON"

    # 3. ASCII-36 (chr(36)) byte -> 422 REJECT_KURAL3_CHR36
    bad_chr36 = ("{" + '"artifact_uri":"a' + chr(36) + 'b.py"' + "}").encode("utf-8")
    st, _, b = handle_g85_http("POST", "/v2/audit/g85-exposure-repair", JSON_HDR, bad_chr36)
    assert st == 422 and json.loads(b)["code"] == "REJECT_KURAL3_CHR36"

    # 4. Path traversal in artifact_uri -> 422 REJECT_G85_SARIF_URI
    st, _, b = handle_g85_http(
        "POST", "/v2/audit/g85-exposure-repair", JSON_HDR, b'{"artifact_uri":"../etc/passwd"}'
    )
    assert st == 422 and json.loads(b)["code"] == "REJECT_G85_SARIF_URI"

    # 5. Bool spoofing on integer field -> 422
    st, _, b = handle_g85_http(
        "POST",
        "/v2/audit/g85-exposure-repair",
        JSON_HDR,
        b'{"loopholes":[{"loophole_id":"L1","propensity_bps":true,"judge_fpr_bps":100}]}',
    )
    assert st == 422 and json.loads(b)["code"] == "REJECT_G85_422"

    # 6. Wrong Content-Type -> 415; oversized body -> 413; wrong method -> 405; unknown path -> 404
    st_415, _, _ = handle_g85_http("POST", "/v2/audit/g85-exposure-repair", {"Content-Type": "text/plain"}, b"{}")
    assert st_415 == 415
    st_413, _, _ = handle_g85_http(
        "POST", "/v2/audit/g85-exposure-repair", JSON_HDR, b" " * (MAX_HTTP_BODY_BYTES_G85 + 1)
    )
    assert st_413 == 413
    st_405, _, _ = handle_g85_http("PUT", "/v2/audit/g85-exposure-repair", JSON_HDR, b"{}")
    assert st_405 == 405
    st_404, _, _ = handle_g85_http("GET", "/v2/audit/does-not-exist", {}, b"")
    assert st_404 == 404


def test_g85_benchmark_and_asgi_lifespan_http() -> None:
    st, _, body = handle_g85_http("POST", "/v2/audit/g85-exposure-repair/benchmark", JSON_HDR, b"{}")
    assert st == 200
    data = json.loads(body)
    assert data["verdict"] == "ACCEPT"
    assert data["benchmark"]["gate_max_bps"] == 68900
    assert data["benchmark"]["vendi_distinct"]["vs1"] > 3.0
    assert data["benchmark"]["vendi_clones"]["vs1"] == 1.0

    # RFC 6962 domain separation check
    assert rfc6962_merkle_root_hex([b"a"]) != rfc6962_merkle_root_hex([b"a", b"b"])

    async def _run_asgi() -> Tuple[int, dict]:
        asgi_app = ProofGateG85ASGIApp()
        sent = []
        scope = {
            "type": "http",
            "method": "GET",
            "path": "/v2/audit/g85-exposure-repair/health",
            "query_string": b"",
            "headers": [],
        }
        async def _recv():
            return {"type": "http.request", "body": b"", "more_body": False}
        async def _send(msg):
            sent.append(msg)
        await asgi_app(scope, _recv, _send)
        return sent[0]["status"], json.loads(sent[1]["body"].decode("utf-8"))

    st_a, payload_a = asyncio.run(_run_asgi())
    assert st_a == 200 and payload_a["status"] == "ok"

import unittest


class TestG85ExposureRepairRouterUnittest(unittest.TestCase):
    def test_01_g85_health_and_rules_endpoints(self) -> None:
        test_g85_health_and_rules_endpoints()

    def test_02_g85_passing_audit_accept_and_merkle_seal(self) -> None:
        test_g85_passing_audit_accept_and_merkle_seal()

    def test_03_g85_hack_and_stub_rejection_json_and_sarif(self) -> None:
        test_g85_hack_and_stub_rejection_json_and_sarif()

    def test_04_g85_fail_closed_security_guards(self) -> None:
        test_g85_fail_closed_security_guards()

    def test_05_g85_benchmark_and_asgi_lifespan_http(self) -> None:
        test_g85_benchmark_and_asgi_lifespan_http()


if __name__ == "__main__":
    unittest.main()
