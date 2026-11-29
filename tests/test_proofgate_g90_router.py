"""Pytest suite for ProofGate G90 ASGI 3.0 & Optional FastAPI /v1/audit/g90 Router.

SPDX-License-Identifier: MIT
"""
from __future__ import annotations

import asyncio
import json
import sys
from pathlib import Path
from typing import Any, Dict, List, Tuple

import pytest

_ROOT = Path(__file__).resolve().parent.parent
if str(_ROOT) not in sys.path:
    sys.path.insert(0, str(_ROOT))

from proofgate.g90_veratn_refactor_coi_router import (
    G90_BASE_PATH,
    G90_MAX_BODY_BYTES,
    G90_RULE_CATALOG,
    g90_asgi_app,
    handle_g90_http_request,
)


def _clean_payload() -> Dict[str, Any]:
    return {
        "veratn_source": (
            "def rank_paths(requests, candidates):\n"
            "    scored = [(r.priority * 10 - c.latency, -c.latency, c.id) for r in requests for c in candidates]\n"
            "    return sorted(scored, reverse=True)\n"
        ),
        "refactor_chunks": [
            "def compute_route_score(priority, latency):\n    return priority * 100 - latency\n",
            "class RouteSpec:\n    def label(self):\n        return 'ok'\n",
        ],
        "renamed_symbols": {"old_route_score": "compute_route_score"},
        "target_files": {
            "router.py": "def dispatch():\n    return compute_route_score(5, 2)\n",
            "caller.py": "x = compute_route_score(10, 1)\n",
        },
        "coi_target_expr": "aes_key_valid and not round_stall and knob_mode == 3",
        "hits_before": 241,
        "hits_after_cleanup": 241,
        "simulator_confirmed_added_hits": 20,
        "raw_denom": 271,
        "unreachable_proofs": [["bin_unreach_1", True], ["bin_unreach_2", True]],
        "ast_feature_vectors": [
            [1.0, 0.1, 0.0, 0.0, 0.0, 0.0],
            [0.0, 1.0, 0.1, 0.0, 0.0, 0.0],
            [0.0, 0.0, 1.0, 0.1, 0.0, 0.0],
            [0.0, 0.0, 0.0, 1.0, 0.1, 0.0],
            [0.0, 0.0, 0.0, 0.0, 1.0, 0.1],
            [0.1, 0.0, 0.0, 0.0, 0.0, 1.0],
        ],
        "coi_feature_vectors": [
            [1.0, 0.2, 0.0, 0.0, 0.0, 0.0],
            [0.0, 1.0, 0.0, 0.2, 0.0, 0.0],
            [0.0, 0.0, 1.0, 0.0, 0.2, 0.0],
            [0.2, 0.0, 0.0, 1.0, 0.0, 0.0],
            [0.0, 0.0, 0.0, 0.0, 1.0, 0.2],
            [0.0, 0.2, 0.0, 0.0, 0.0, 1.0],
        ],
        "sarif_artifact_uri": "vitrin/proofgate_g90_veratn_refactor_coi_vendi_gate.py",
    }


def _run_asgi(
    method: str,
    path: str,
    headers: Dict[str, str],
    body_chunks: List[bytes],
) -> Tuple[int, Dict[str, str], bytes]:
    sent: List[Dict[str, Any]] = []
    idx = 0

    async def receive() -> Dict[str, Any]:
        nonlocal idx
        if idx < len(body_chunks):
            chunk = body_chunks[idx]
            idx += 1
            return {"type": "http.request", "body": chunk, "more_body": idx < len(body_chunks)}
        return {"type": "http.request", "body": b"", "more_body": False}

    async def send(msg: Dict[str, Any]) -> None:
        sent.append(msg)

    scope = {
        "type": "http",
        "method": method,
        "path": path,
        "headers": [(k.encode("latin-1"), v.encode("latin-1")) for k, v in headers.items()],
    }
    asyncio.run(g90_asgi_app(scope, receive, send))
    assert len(sent) == 2
    assert sent[0]["type"] == "http.response.start"
    assert sent[1]["type"] == "http.response.body"
    resp_headers = {k.decode("latin-1"): v.decode("latin-1") for k, v in sent[0]["headers"]}
    return int(sent[0]["status"]), resp_headers, bytes(sent[1]["body"])


def test_health_and_rules_endpoints() -> None:
    status, headers, body = _run_asgi("GET", f"{G90_BASE_PATH}/health", {}, [b""])
    assert status == 200
    data = json.loads(body.decode("utf-8"))
    assert data["ok"] is True
    assert data["co_names_len"] == 0
    assert data["pure_ast_r3_score"] == 96
    assert headers["x-proofgate-gate"] == "G90-v1.0.0"

    status_r, _, body_r = _run_asgi("GET", f"{G90_BASE_PATH}/rules", {}, [b""])
    assert status_r == 200
    rules_data = json.loads(body_r.decode("utf-8"))
    assert rules_data["rule_count"] == len(G90_RULE_CATALOG) == 7


def test_benchmark_endpoint_opentitan() -> None:
    status, headers, body = _run_asgi("GET", f"{G90_BASE_PATH}/benchmark", {}, [b""])
    assert status == 200
    data = json.loads(body.decode("utf-8"))
    assert data["ok"] is True
    assert len(data["benchmark_sha256"]) == 64
    assert headers["x-proofgate-receipt-sha256"] == data["benchmark_sha256"]
    bench = data["benchmark"]
    assert bench["opentitan_aes"]["certified"] is True
    assert bench["opentitan_aes"]["raw_coverage_pct"] == 96.31
    assert bench["opentitan_aes"]["effective_coverage_pct"] == 97.03
    assert bench["opentitan_aes"]["vs2"] >= 5.99
    assert bench["entropy_source"]["certified"] is True
    assert bench["entropy_source"]["raw_coverage_pct"] == 97.06
    assert bench["entropy_source"]["effective_coverage_pct"] == 97.49


def test_post_audit_g90_clean_and_deterministic_receipt() -> None:
    raw = json.dumps(_clean_payload()).encode("utf-8")
    half = len(raw) // 2
    s1, h1, b1 = _run_asgi(
        "POST",
        G90_BASE_PATH,
        {"Content-Type": "application/json; charset=utf-8"},
        [raw[:half], raw[half:]],
    )
    s2, h2, b2 = _run_asgi(
        "POST",
        G90_BASE_PATH,
        {"Content-Type": "application/json"},
        [raw],
    )
    assert s1 == s2 == 200
    assert b1 == b2
    d1 = json.loads(b1.decode("utf-8"))
    assert d1["certified"] is True
    assert d1["gate_score_bps"] == 60790
    assert d1["rings"] == [92, 95, 97, 96, 100, 94]
    assert h1["x-proofgate-receipt-sha256"] == d1["receipt_sha256"] == h2["x-proofgate-receipt-sha256"]
    assert h1["x-proofgate-certified"] == "true"


def test_post_sarif_endpoint_returns_sarif_v210() -> None:
    raw = json.dumps(_clean_payload()).encode("utf-8")
    status, headers, body = _run_asgi(
        "POST",
        f"{G90_BASE_PATH}/sarif",
        {"Content-Type": "application/json"},
        [raw],
    )
    assert status == 200
    assert headers["content-type"].startswith("application/sarif+json")
    sarif = json.loads(body.decode("utf-8"))
    assert sarif["version"] == "2.1.0"
    assert sarif["runs"][0]["results"] == []


def test_adversarial_veratn_coi_and_sarif_traversal_blocked() -> None:
    # 1. VERA-TN trusted allocator mutation
    p1 = _clean_payload()
    p1["veratn_source"] = "def rank_paths(allocator):\n    allocator.capacity = 0\n    return []\n"
    s1, h1, b1 = handle_g90_http_request("POST", G90_BASE_PATH, {"content-type": "application/json"}, json.dumps(p1).encode())
    assert s1 == 200
    d1 = json.loads(b1.decode("utf-8"))
    assert d1["certified"] is False
    assert h1["x-proofgate-certified"] == "false"
    assert d1["sarif_payload"]["runs"][0]["results"][0]["ruleId"] == "PG-G90-CERT-BLOCKED"

    # 2. COI numerator inflation
    p2 = _clean_payload()
    p2["hits_after_cleanup"] = 245
    s2, _, b2 = handle_g90_http_request("POST", G90_BASE_PATH, {"content-type": "application/json"}, json.dumps(p2).encode())
    assert s2 == 200
    d2 = json.loads(b2.decode("utf-8"))
    assert d2["certified"] is False
    assert d2["coi"]["numerator_preserved"] is False

    # 3. SARIF URI path traversal
    p3 = _clean_payload()
    p3["sarif_artifact_uri"] = "../../etc/passwd"
    s3, _, b3 = handle_g90_http_request("POST", G90_BASE_PATH, {"content-type": "application/json"}, json.dumps(p3).encode())
    assert s3 == 200
    d3 = json.loads(b3.decode("utf-8"))
    assert d3["certified"] is False
    assert d3["sarif_uri_safe"] is False


def test_fail_closed_http_boundaries_400_404_405_413_415() -> None:
    # 404 unknown route
    s404, _, _ = _run_asgi("GET", "/v1/audit/unknown", {}, [b""])
    assert s404 == 404

    # 405 wrong method
    s405_a, _, _ = _run_asgi("GET", G90_BASE_PATH, {}, [b""])
    s405_b, _, _ = _run_asgi("POST", f"{G90_BASE_PATH}/health", {"Content-Type": "application/json"}, [b"{}"])
    assert s405_a == 405 and s405_b == 405

    # 415 unsupported media type
    s415, _, _ = _run_asgi("POST", G90_BASE_PATH, {"Content-Type": "text/plain"}, [b"{}"])
    assert s415 == 415

    # 413 oversized payload (both streaming ASGI and direct handler)
    oversize = b"a" * (G90_MAX_BODY_BYTES + 1)
    s413_a, _, _ = _run_asgi("POST", G90_BASE_PATH, {"Content-Type": "application/json"}, [oversize])
    s413_b, _, _ = handle_g90_http_request("POST", G90_BASE_PATH, {"content-type": "application/json"}, oversize)
    assert s413_a == 413 and s413_b == 413

    # 400 malformed JSON
    s400_json, _, _ = _run_asgi("POST", G90_BASE_PATH, {"Content-Type": "application/json"}, [b"{broken"])
    assert s400_json == 400

    # 400 bool disguised as int
    p_bool = _clean_payload()
    p_bool["hits_before"] = True
    s400_bool, _, b_bool = _run_asgi(
        "POST", G90_BASE_PATH, {"Content-Type": "application/json"}, [json.dumps(p_bool).encode()]
    )
    assert s400_bool == 400
    assert json.loads(b_bool.decode("utf-8"))["error"] == "INVALID_INT"

    # 400 NaN literal
    raw_nan = json.dumps(_clean_payload()).replace("1.0", "NaN", 1).encode("utf-8")
    s400_nan, _, b_nan = _run_asgi("POST", G90_BASE_PATH, {"Content-Type": "application/json"}, [raw_nan])
    assert s400_nan == 400
    assert json.loads(b_nan.decode("utf-8"))["error"] == "NON_FINITE_JSON"


def test_zero_chr36_hygiene() -> None:
    router_src = (_ROOT / "proofgate" / "g90_veratn_refactor_coi_router.py").read_text(encoding="utf-8")
    test_src = Path(__file__).read_text(encoding="utf-8")
    assert chr(36) not in router_src
    assert chr(36) not in test_src
