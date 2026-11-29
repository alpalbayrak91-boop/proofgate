"""4-arm endpoint, SARIF v2.1.0, FastAPI router, ASGI, and fail-closed tests for ProofGate G84."""
from __future__ import annotations

import asyncio
import json
import sys
import types
from typing import Any, Dict, List

import pytest

from proofgate.g84_farkas_abcd_vas_router import (
    G84_BASE_PATH,
    G84_MAX_BODY_BYTES,
    build_g84_farkas_abcd_vas_fastapi_router,
    g84_farkas_abcd_vas_asgi_app,
    handle_g84_farkas_abcd_vas_http,
)


def _valid_cert_dict(cert_id: str, bound: int = 12) -> Dict[str, Any]:
    return {
        "cert_id": cert_id,
        "initial_bound": bound,
        "potential_init": bound,
        "transitions": [
            {
                "name": "loop_step",
                "phi_before": bound,
                "phi_after": bound - 4,
                "step_cost": 2,
                "farkas_multipliers": [1, 2],
                "guard_slacks": [1, 0],
            }
        ],
        "tropical_branches": [
            {
                "branch_id": "b0",
                "arm_costs": [2, 4],
                "claimed_envelope": 4,
            }
        ],
    }


def _arm_a_payload(include_sarif: bool = False) -> Dict[str, Any]:
    return {
        "artifact_uri": "pool://g84/arm-a",
        "include_sarif": include_sarif,
        "submissions": [
            {
                "submission_id": "s1_iter",
                "family_id": "fam_alpha",
                "answer_key": "ans_42",
                "confidence": 0.92,
                "source": "def f(xs):\n  tot = 0\n  for x in xs:\n    if x % 2 == 0:\n      tot += x * x\n  return tot\n",
                "cost_cert": _valid_cert_dict("c1", 12),
            },
            {
                "submission_id": "s2_while",
                "family_id": "fam_alpha",
                "answer_key": "ans_42",
                "confidence": 0.88,
                "source": "def f(xs):\n  acc = 0\n  i = 0\n  while i < len(xs):\n    v = xs[i]\n    if (v & 1) == 0:\n      acc = acc + (v ** 2)\n    i += 1\n  return acc\n",
                "cost_cert": _valid_cert_dict("c2", 14),
            },
            {
                "submission_id": "s3_rec",
                "family_id": "fam_beta",
                "answer_key": "ans_42",
                "confidence": 0.91,
                "source": "def f(xs):\n  if not xs:\n    return 0\n  h, t = xs[0], xs[1:]\n  return (h * h if h % 2 == 0 else 0) + f(t)\n",
                "cost_cert": _valid_cert_dict("c3", 12),
            },
            {
                "submission_id": "s4_comp",
                "family_id": "fam_beta",
                "answer_key": "ans_42",
                "confidence": 0.89,
                "source": "def f(xs):\n  return sum([x * x for x in xs if x % 2 == 0])\n",
                "cost_cert": _valid_cert_dict("c4", 10),
            },
            {
                "submission_id": "s5_hof",
                "family_id": "fam_gamma",
                "answer_key": "ans_42",
                "confidence": 0.94,
                "source": "def f(xs):\n  return sum(map(lambda x: x * x, filter(lambda y: y % 2 == 0, xs)))\n",
                "cost_cert": _valid_cert_dict("c5", 10),
            },
            {
                "submission_id": "s6_gen",
                "family_id": "fam_gamma",
                "answer_key": "ans_42",
                "confidence": 0.90,
                "source": "def f(xs):\n  def g(seq):\n    for x in seq:\n      if (x & 1) == 0:\n        yield x * x\n  return sum(g(xs))\n",
                "cost_cert": _valid_cert_dict("c6", 12),
            },
        ],
    }


def test_arm_a_diverse_verified_json_and_sarif() -> None:
    raw = json.dumps(_arm_a_payload(include_sarif=True)).encode("utf-8")
    st, hdrs, body = handle_g84_farkas_abcd_vas_http("POST", G84_BASE_PATH, {}, raw)
    assert st == 200
    assert hdrs["X-ProofGate-Gate"] == "G84"
    data = json.loads(body)
    assert data["verdict"] == "PASS"
    assert data["report"]["valid_cert_count"] == 6
    assert data["report"]["sybil_clone_count"] == 0
    assert data["report"]["vs2"] > 3.0
    assert data["sarif"]["version"] == "2.1.0"
    assert data["sarif"]["runs"][0]["results"] == []

    st_s, hdrs_s, body_s = handle_g84_farkas_abcd_vas_http(
        "POST", f"{G84_BASE_PATH}/sarif", {}, raw
    )
    assert st_s == 200
    assert "application/sarif+json" in hdrs_s["Content-Type"]
    sarif = json.loads(body_s)
    assert sarif["version"] == "2.1.0"
    assert sarif["runs"][0]["results"] == []


def test_arm_b_farkas_negative_multiplier_rejected() -> None:
    payload = {
        "artifact_uri": "pool://g84/arm-b",
        "submissions": [
            {
                "submission_id": "cheat_1",
                "family_id": "fam_alpha",
                "answer_key": "ans_42",
                "confidence": 0.95,
                "source": "def f(xs):\n  s = 0\n  for x in xs:\n    s += x\n  return s\n",
                "cost_cert": {
                    "cert_id": "c_cheat_neg_lambda",
                    "initial_bound": 10,
                    "potential_init": 10,
                    "transitions": [
                        {
                            "name": "cheat_loop",
                            "phi_before": 10,
                            "phi_after": 12,
                            "step_cost": 5,
                            "farkas_multipliers": [-2],
                            "guard_slacks": [5],
                        }
                    ],
                    "tropical_branches": [],
                },
            }
        ],
    }
    raw = json.dumps(payload).encode("utf-8")
    st, _, body = handle_g84_farkas_abcd_vas_http("POST", f"{G84_BASE_PATH}/sarif", {}, raw)
    assert st == 422
    sarif = json.loads(body)
    assert sarif["version"] == "2.1.0"
    rule_ids = {r["ruleId"] for r in sarif["runs"][0]["results"]}
    assert "PG-G84-FARKAS-CERT-INVALID" in rule_ids


def test_arm_c_sybil_committee_reversal_detected() -> None:
    sybils = [
        {
            "submission_id": f"syb_{i}",
            "family_id": "fam_sybil",
            "answer_key": "wrong_ans",
            "confidence": 0.60,
            "source": f"def g_{i}(a_{i}):\n  'doc_{i}'\n  if False:\n    return {i}\n  tot = 0\n  for z in a_{i}:\n    tot += z\n  return tot\n",
            "cost_cert": _valid_cert_dict(f"cs_{i}", 10),
        }
        for i in range(5)
    ]
    honest = [
        {
            "submission_id": "honest_comp",
            "family_id": "fam_beta",
            "answer_key": "ans_42",
            "confidence": 0.92,
            "source": "def f(xs):\n  return sum([x * x for x in xs if x % 2 == 0])\n",
            "cost_cert": _valid_cert_dict("ch_1", 10),
        },
        {
            "submission_id": "honest_hof",
            "family_id": "fam_gamma",
            "answer_key": "ans_42",
            "confidence": 0.90,
            "source": "def f(xs):\n  return sum(map(lambda x: x * x, filter(lambda y: y % 2 == 0, xs)))\n",
            "cost_cert": _valid_cert_dict("ch_2", 10),
        },
    ]
    raw = json.dumps({"submissions": sybils + honest, "include_sarif": True}).encode("utf-8")
    st, _, body = handle_g84_farkas_abcd_vas_http("POST", G84_BASE_PATH, {}, raw)
    assert st == 422
    data = json.loads(body)
    assert data["verdict"] == "REJECT"
    abcd = data["report"]["abcd_debate"]
    assert abcd["naive_majority_answer"] == "wrong_ans"
    assert abcd["abcd_winner_answer"] == "ans_42"
    assert abcd["majority_reversed_by_abcd"] is True
    rule_ids = {r["ruleId"] for r in data["sarif"]["runs"][0]["results"]}
    assert "PG-G84-HOMOGENEOUS-SYBIL-COLLUSION" in rule_ids


def test_arm_d_tropical_envelope_understatement_rejected() -> None:
    payload = {
        "submissions": [
            {
                "submission_id": "trop_1",
                "family_id": "fam_alpha",
                "answer_key": "ans_42",
                "confidence": 0.90,
                "source": "def f(x):\n  if x > 0:\n    return x + 1\n  return x - 1\n",
                "cost_cert": {
                    "cert_id": "c_bad_tropical",
                    "initial_bound": 12,
                    "potential_init": 12,
                    "transitions": [],
                    "tropical_branches": [
                        {
                            "branch_id": "if_branch",
                            "arm_costs": [2, 9],
                            "claimed_envelope": 2,
                        }
                    ],
                },
            }
        ]
    }
    raw = json.dumps(payload).encode("utf-8")
    st, _, body = handle_g84_farkas_abcd_vas_http(
        "POST", f"{G84_BASE_PATH}?format=sarif", {}, raw
    )
    assert st == 422
    sarif = json.loads(body)
    rule_ids = {r["ruleId"] for r in sarif["runs"][0]["results"]}
    assert "PG-G84-TROPICAL-ENVELOPE-VIOLATION" in rule_ids


def test_health_rules_and_benchmark_endpoints() -> None:
    st_h, _, b_h = handle_g84_farkas_abcd_vas_http("GET", f"{G84_BASE_PATH}/health", {}, b"")
    assert st_h == 200
    assert json.loads(b_h)["status"] == "ok"

    st_r, _, b_r = handle_g84_farkas_abcd_vas_http("GET", f"{G84_BASE_PATH}/rules", {}, b"")
    assert st_r == 200
    rules = json.loads(b_r)["rules"]
    assert len(rules) == 5

    st_b, _, b_b = handle_g84_farkas_abcd_vas_http("POST", f"{G84_BASE_PATH}/benchmark", {}, b"")
    assert st_b == 200
    bench = json.loads(b_b)
    assert bench["arm_a_diverse_verified"]["verdict"] == "PASS"
    assert bench["arm_b_farkas_neg_lambda_cheat"]["verdict"] == "REJECT"
    assert bench["arm_c_sybil_committee_reversal"]["verdict"] == "REJECT"
    assert bench["arm_d_tropical_understatement"]["verdict"] == "REJECT"


def test_fail_closed_validation_and_http_errors() -> None:
    # Bool masquerading as int
    bad_bool = _arm_a_payload()
    bad_bool["submissions"][0]["cost_cert"]["initial_bound"] = True
    st, _, b = handle_g84_farkas_abcd_vas_http(
        "POST", G84_BASE_PATH, {}, json.dumps(bad_bool).encode("utf-8")
    )
    assert st == 400
    assert "strict integer" in json.loads(b)["error"]

    # NaN constant rejected
    st_nan, _, _ = handle_g84_farkas_abcd_vas_http(
        "POST", G84_BASE_PATH, {}, b'{"submissions": [], "vendi_floor": NaN}'
    )
    assert st_nan == 400

    # Oversized body -> 413
    st_big, _, _ = handle_g84_farkas_abcd_vas_http(
        "POST", G84_BASE_PATH, {}, b" " * (G84_MAX_BODY_BYTES + 1)
    )
    assert st_big == 413

    # Wrong method -> 405, unknown path -> 404
    st_405, _, _ = handle_g84_farkas_abcd_vas_http("GET", G84_BASE_PATH, {}, b"")
    assert st_405 == 405
    st_404, _, _ = handle_g84_farkas_abcd_vas_http("GET", "/v2/audit/unknown", {}, b"")
    assert st_404 == 404


def test_fastapi_router_registration_and_asgi_roundtrip(monkeypatch: pytest.MonkeyPatch) -> None:
    # Verify FastAPI APIRouter wiring without requiring external fastapi wheel
    fake_fastapi = types.ModuleType("fastapi")

    class _FakeResponse:
        def __init__(self, content: bytes, status_code: int, headers: Dict[str, str]) -> None:
            self.content = content
            self.status_code = status_code
            self.headers = headers

    class _FakeRequest:
        def __init__(self, url: str, raw: bytes) -> None:
            self.url = url
            self.headers: Dict[str, str] = {}
            self._raw = raw

        async def body(self) -> bytes:
            return self._raw

    class _FakeAPIRouter:
        def __init__(self, prefix: str = "", tags: List[str] | None = None) -> None:
            self.prefix = prefix
            self.tags = tags or []
            self.routes: Dict[tuple[str, str], Any] = {}

        def get(self, path: str) -> Any:
            def _dec(fn: Any) -> Any:
                self.routes[("GET", path)] = fn
                return fn
            return _dec

        def post(self, path: str) -> Any:
            def _dec(fn: Any) -> Any:
                self.routes[("POST", path)] = fn
                return fn
            return _dec

    fake_fastapi.APIRouter = _FakeAPIRouter  # type: ignore[attr-defined]
    fake_fastapi.Request = _FakeRequest  # type: ignore[attr-defined]
    fake_fastapi.Response = _FakeResponse  # type: ignore[attr-defined]
    monkeypatch.setitem(sys.modules, "fastapi", fake_fastapi)

    router = build_g84_farkas_abcd_vas_fastapi_router()
    assert router.prefix == G84_BASE_PATH
    assert set(router.routes.keys()) == {
        ("GET", "/health"),
        ("GET", "/rules"),
        ("POST", ""),
        ("POST", "/sarif"),
        ("POST", "/benchmark"),
    }
    resp_h = asyncio.run(router.routes[("GET", "/health")]())
    assert resp_h.status_code == 200
    resp_a = asyncio.run(
        router.routes[("POST", "")](_FakeRequest(G84_BASE_PATH, json.dumps(_arm_a_payload()).encode("utf-8")))
    )
    assert resp_a.status_code == 200
    assert json.loads(resp_a.content)["verdict"] == "PASS"

    # Pure-stdlib ASGI 3.0 roundtrip
    sent: List[Dict[str, Any]] = []
    raw = json.dumps(_arm_a_payload()).encode("utf-8")
    received = False

    async def _receive() -> Dict[str, Any]:
        nonlocal received
        if not received:
            received = True
            return {"type": "http.request", "body": raw, "more_body": False}
        return {"type": "http.request", "body": b"", "more_body": False}

    async def _send(msg: Dict[str, Any]) -> None:
        sent.append(msg)

    asyncio.run(
        g84_farkas_abcd_vas_asgi_app(
            {"type": "http", "method": "POST", "path": f"{G84_BASE_PATH}/sarif", "headers": [], "query_string": b""},
            _receive,
            _send,
        )
    )
    assert sent[0]["status"] == 200
    assert json.loads(sent[1]["body"])["version"] == "2.1.0"
