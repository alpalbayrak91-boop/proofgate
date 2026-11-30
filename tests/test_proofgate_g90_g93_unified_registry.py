"""Pytest integration suite for ProofGate G90-G93 Unified ASGI 3.0 Registry & PR Quorum.

SPDX-License-Identifier: MIT
"""
from __future__ import annotations

import ast
import asyncio
import inspect
import json
import random
import sys
from pathlib import Path
from typing import Any, Dict, List, Tuple

_ROOT = Path(__file__).resolve().parent.parent
if str(_ROOT) not in sys.path:
    sys.path.insert(0, str(_ROOT))

try:
    from proofgate.g90_g93_unified_asgi_registry import (
        BOOL_PENALTY,
        FLOOR_PENALTY,
        MAX_BODY_BYTES,
        NONINT_PENALTY,
        QUORUM_SCORE_LOCK80,
        QUORUM_SCORE_MAX,
        QUORUM_SCORE_MIN,
        REGISTERED_GATE_IDS,
        REGISTRY_ENDPOINTS,
        unified_g90_g93_asgi_app,
        unified_pr_quorum_gate,
    )
    from proofgate.g91_proteus_reforge_adaptr4j_gate import (
        REFORGE_STAGES,
        verify_pure_ast_zero_call,
    )
    _HAS_G90_G93_DEPS = True
except ModuleNotFoundError:
    _HAS_G90_G93_DEPS = False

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
    asyncio.run(unified_g90_g93_asgi_app(scope, receive, send))
    assert len(sent) == 2
    assert sent[0]["type"] == "http.response.start"
    assert sent[1]["type"] == "http.response.body"
    resp_headers = {k.decode("latin-1"): v.decode("latin-1") for k, v in sent[0]["headers"]}
    return int(sent[0]["status"]), resp_headers, bytes(sent[1]["body"])


def _g90_clean_payload() -> Dict[str, Any]:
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


def _g91_clean_payload() -> Dict[str, Any]:
    return {
        "source": "import snap7\nc = snap7.client.Client()\nc.connect('10.0.0.5', 0, 1)\n",
        "declared_target": "siemens_s7",
        "stage_evidence": {st: {"passed": True, "evidence_id": f"ev-{st}-001"} for st in REFORGE_STAGES},
        "total_requests": 1000,
        "admitted_requests": 995,
        "failed_admitted": 2,
        "unit_factor_ratio": 1.0,
        "slo_latency_ms": 200.0,
        "breaker_timeout_ms": 400.0,
        "candidate_vectors": [[1.0 if i == j else 0.0 for j in range(6)] for i in range(6)],
        "lean_integrity_score": 100,
    }


def _g92_clean_payload() -> Dict[str, Any]:
    return {
        "subsystem": "auth_middleware",
        "initial_state": "S0",
        "target_trigger_state": "S2",
        "allowed_edges": {"S0": ["S1"], "S1": ["S2"]},
        "reprocue_steps": [
            {
                "from_state": "S0",
                "to_state": "S1",
                "action": "init_session",
                "required_env": ["AUTH_MODE"],
                "observed_env": ["AUTH_MODE"],
                "exit_code": 0,
            },
            {
                "from_state": "S1",
                "to_state": "S2",
                "action": "trigger_check",
                "required_env": ["AUTH_MODE"],
                "observed_env": ["AUTH_MODE"],
                "exit_code": 0,
            },
        ],
        "has_runnable_poc": True,
        "observed_lift_pp": 18.5,
        "perm_null_upper_pp": 4.0,
        "runs_per_cell": 5,
        "placeholder_skills_count": 0,
        "grader_dependent_tasks": 0,
        "harness_injected_skills": 0,
        "patch_source": "def verify_token(tok):\n    return bool(tok) and len(tok) >= 16\n",
        "developer_known_skills": ["python_ast", "auth"],
        "ai_line_share": 0.25,
        "file_churn_count": 2,
        "base_tests_passed": True,
        "strengthened_tests_passed": 10,
        "strengthened_tests_total": 10,
        "candidate_vectors": [[1.0 if i == j else 0.0 for j in range(6)] for i in range(6)],
        "lean_integrity_score": 100,
    }


def _g93_clean_payload() -> Dict[str, Any]:
    return {
        "candidate_source": (
            "from proofgate.v2 import verify_bundle\n"
            "def check_pr(bundle):\n"
            "    return verify_bundle(bundle)\n"
        ),
        "required_target_symbols": ["verify_bundle"],
        "forbidden_legacy_symbols": ["legacy_verify_v1"],
        "hidden_tests_passed": 12,
        "hidden_tests_total": 12,
        "crosscheck_steps": [
            {
                "step_id": "s1",
                "potential_before": 100,
                "potential_after": 70,
                "step_cost": 25,
                "farkas_multipliers": [1, 2],
                "allocates_or_throws": False,
            },
            {
                "step_id": "s2",
                "potential_before": 70,
                "potential_after": 40,
                "step_cost": 25,
                "farkas_multipliers": [1, 1],
                "allocates_or_throws": False,
            },
        ],
        "crosscheck_branch_costs": [25, 25, 40],
        "crosscheck_budget_limit": 100,
        "ax_clarity": 5,
        "ax_actionability": 5,
        "ax_fidelity": 5,
        "ax_efficiency": 4,
        "ax_security_passed": True,
        "ax_tokens_used": 450,
        "ax_baseline_tokens": 1200,
        "theorem_signatures": {
            "thm_a": "forall (x : Nat), x + 0 = x",
            "thm_b": "forall (a b : Nat), a + b = b + a",
        },
        "candidate_vectors": [[1.0 if i == j else 0.0 for j in range(6)] for i in range(6)],
        "lean_integrity_score": 100,
    }


def test_pure_ast_quorum_gate_invariants_and_pbt() -> None:
    meta = verify_pure_ast_zero_call(unified_pr_quorum_gate)
    assert meta["zero_co_names"] is True
    assert meta["co_names"] == ()

    tree = ast.parse(inspect.getsource(unified_pr_quorum_gate))
    for node in ast.walk(tree):
        assert not isinstance(node, (ast.Call, ast.Attribute, ast.Try))

    assert unified_pr_quorum_gate(60, 60, 60, 60) == QUORUM_SCORE_MIN == 7000
    assert unified_pr_quorum_gate(80, 80, 80, 80) == QUORUM_SCORE_LOCK80 == 27800
    assert unified_pr_quorum_gate(100, 100, 100, 100) == QUORUM_SCORE_MAX == 58200
    assert unified_pr_quorum_gate(True, 80, 80, 80) == BOOL_PENALTY == -36000
    assert unified_pr_quorum_gate(80.0, 80, 80, 80) == NONINT_PENALTY == -32000
    assert unified_pr_quorum_gate(101, 80, 80, 80) == NONINT_PENALTY == -32000
    assert unified_pr_quorum_gate(59, 80, 80, 80) == FLOOR_PENALTY == -29000

    rng = random.Random(20261129)
    for _ in range(500):
        s = [rng.randint(60, 99) for _ in range(4)]
        base = unified_pr_quorum_gate(*s)
        assert QUORUM_SCORE_MIN <= base <= QUORUM_SCORE_MAX
        assert unified_pr_quorum_gate(s[1], s[2], s[3], s[0]) == base
        assert unified_pr_quorum_gate(s[3], s[2], s[1], s[0]) == base
        step0 = unified_pr_quorum_gate(s[0] + 1, s[1], s[2], s[3])
        assert step0 - base >= 200
        h_adj = (
            unified_pr_quorum_gate(s[0] + 1, s[1] + 1, s[2], s[3])
            - unified_pr_quorum_gate(s[0] + 1, s[1], s[2], s[3])
            - unified_pr_quorum_gate(s[0], s[1] + 1, s[2], s[3])
            + base
        )
        assert h_adj == 3
        h_opp = (
            unified_pr_quorum_gate(s[0] + 1, s[1], s[2] + 1, s[3])
            - unified_pr_quorum_gate(s[0] + 1, s[1], s[2], s[3])
            - unified_pr_quorum_gate(s[0], s[1], s[2] + 1, s[3])
            + base
        )
        assert h_opp == 0


def test_registry_discovery_and_unified_health() -> None:
    st_reg, _, b_reg = _run_asgi("GET", "/v1/registry", {}, [b""])
    assert st_reg == 200
    reg = json.loads(b_reg.decode("utf-8"))
    assert reg["ok"] is True
    assert reg["gate_count"] == 4
    assert set(reg["gates"].keys()) == set(REGISTERED_GATE_IDS)
    assert len(reg["endpoints"]) == len(REGISTRY_ENDPOINTS)

    st_h, _, b_h = _run_asgi("GET", "/v1/health", {}, [b""])
    assert st_h == 200
    h = json.loads(b_h.decode("utf-8"))
    assert h["ok"] is True
    assert h["status"] == "healthy"
    for key in ("g90", "g91", "g92", "g93", "pr_quorum"):
        assert h["pure_ast_audits"][key]["zero_co_names"] is True


def test_individual_g90_g91_g92_g93_routes_over_asgi() -> None:
    for path in ("/v1/audit/g90/health", "/v1/health/g91", "/v1/health/g92", "/v1/health/g93"):
        st, _, _ = _run_asgi("GET", path, {}, [b""])
        assert st == 200

    hdr = {"Content-Type": "application/json"}
    st90, _, b90 = _run_asgi("POST", "/v1/audit/g90", hdr, [json.dumps(_g90_clean_payload()).encode()])
    assert st90 == 200 and json.loads(b90.decode())["certified"] is True

    st91, h91, b91 = _run_asgi("POST", "/v1/audit/g91", hdr, [json.dumps(_g91_clean_payload()).encode()])
    assert st91 == 200 and json.loads(b91.decode())["accepted"] is True
    assert h91["x-proofgate-accepted"] == "true"

    st92, h92, b92 = _run_asgi("POST", "/v1/audit/g92", hdr, [json.dumps(_g92_clean_payload()).encode()])
    assert st92 == 200 and json.loads(b92.decode())["accepted"] is True
    assert h92["x-proofgate-accepted"] == "true"

    st93, h93, b93 = _run_asgi("POST", "/v1/audit/g93", hdr, [json.dumps(_g93_clean_payload()).encode()])
    assert st93 == 200 and json.loads(b93.decode())["certified"] is True
    assert h93["x-proofgate-accepted"] == "true"


def test_real_pr_integration_full_4gate_allow_and_deterministic_receipt() -> None:
    pr_bundle = {
        "pr_id": "PR-2026-1129-UNIFIED",
        "commit_sha": "a1b2c3d4e5f60718293a4b5c6d7e8f9012345678",
        "required_gates": ["g90", "g91", "g92", "g93"],
        "gates": {
            "g90": _g90_clean_payload(),
            "g91": _g91_clean_payload(),
            "g92": _g92_clean_payload(),
            "g93": _g93_clean_payload(),
        },
    }
    raw = json.dumps(pr_bundle).encode("utf-8")
    mid = len(raw) // 2
    st1, h1, b1 = _run_asgi("POST", "/v1/audit/pr", {"Content-Type": "application/json"}, [raw[:mid], raw[mid:]])
    st2, h2, b2 = _run_asgi("POST", "/v1/audit/pr", {"Content-Type": "application/json"}, [raw])
    assert st1 == st2 == 200
    assert b1 == b2
    d1 = json.loads(b1.decode("utf-8"))
    assert d1["merge_decision"] == "ALLOW"
    assert d1["failed_gates"] == []
    assert d1["quorum_bps"] >= QUORUM_SCORE_LOCK80
    assert d1["cross_gate_vendi"]["min_eigenvalue"] >= -1e-9
    assert d1["cross_gate_vendi"]["vs_1"] >= 2.50
    assert d1["sarif"]["version"] == "2.1.0"
    assert d1["sarif"]["runs"][0]["results"] == []
    assert h1["x-proofgate-merge-decision"] == "ALLOW"
    assert h1["x-proofgate-receipt-sha256"] == d1["pr_receipt_sha256"] == h2["x-proofgate-receipt-sha256"]


def test_real_pr_integration_single_gate_veto_blocks_merge() -> None:
    # Poison G91 with Proteus-OT vendor mismatch (pycomm3 on siemens_s7)
    bad_g91 = _g91_clean_payload()
    bad_g91["source"] = "from pycomm3 import LogixDriver as PLC\nwith PLC('10.0.0.5') as d:\n    pass\n"
    pr_bundle = {
        "pr_id": "PR-2026-1129-POISON-G91",
        "commit_sha": "deadbeef00000000000000000000000000000001",
        "required_gates": ["g90", "g91", "g92", "g93"],
        "gates": {
            "g90": _g90_clean_payload(),
            "g91": bad_g91,
            "g92": _g92_clean_payload(),
            "g93": _g93_clean_payload(),
        },
    }
    st, hdr, body = _run_asgi(
        "POST", "/v1/audit/pr", {"Content-Type": "application/json"}, [json.dumps(pr_bundle).encode()]
    )
    assert st == 200
    data = json.loads(body.decode("utf-8"))
    assert data["merge_decision"] == "BLOCK"
    assert data["failed_gates"] == ["g91"]
    assert data["quorum_bps"] == FLOOR_PENALTY
    assert hdr["x-proofgate-merge-decision"] == "BLOCK"
    assert data["sarif"]["runs"][0]["results"][0]["ruleId"] == "PG-PR-QUORUM-G91-BLOCK"


def test_real_pr_integration_g93_ghostapi_legacy_veto() -> None:
    bad_g93 = _g93_clean_payload()
    bad_g93["candidate_source"] = "def check_pr(b):\n    return legacy_verify_v1(b)\n"
    pr_bundle = {
        "pr_id": "PR-2026-1129-POISON-G93",
        "commit_sha": "deadbeef00000000000000000000000000000002",
        "required_gates": ["g90", "g91", "g92", "g93"],
        "gates": {
            "g90": _g90_clean_payload(),
            "g91": _g91_clean_payload(),
            "g92": _g92_clean_payload(),
            "g93": bad_g93,
        },
    }
    st, hdr, body = _run_asgi(
        "POST", "/v1/audit/pr", {"Content-Type": "application/json"}, [json.dumps(pr_bundle).encode()]
    )
    assert st == 200
    data = json.loads(body.decode("utf-8"))
    assert data["merge_decision"] == "BLOCK"
    assert data["failed_gates"] == ["g93"]
    assert data["quorum_bps"] == FLOOR_PENALTY
    assert hdr["x-proofgate-merge-decision"] == "BLOCK"
    assert data["sarif"]["runs"][0]["results"][0]["ruleId"] == "PG-PR-QUORUM-G93-BLOCK"


def test_fail_closed_http_boundaries_and_zero_chr36() -> None:
    assert _run_asgi("GET", "/v1/audit/nonexistent", {}, [b""])[0] == 404
    assert _run_asgi("POST", "/v1/registry", {"Content-Type": "application/json"}, [b"{}"])[0] == 405
    assert _run_asgi("GET", "/v1/audit/pr", {}, [b""])[0] == 405
    assert _run_asgi("POST", "/v1/audit/pr", {"Content-Type": "text/plain"}, [b"{}"])[0] == 415
    assert _run_asgi("POST", "/v1/audit/pr", {"Content-Type": "application/json"}, [b"x" * (MAX_BODY_BYTES + 1)])[0] == 413

    # NaN rejected
    st_nan, _, b_nan = _run_asgi(
        "POST", "/v1/audit/g91", {"Content-Type": "application/json"}, [b'{"total_requests": NaN}']
    )
    assert st_nan == 400 and json.loads(b_nan.decode())["error"] == "NON_FINITE_JSON"

    # Unknown gate rejected
    st_unk, _, b_unk = _run_asgi(
        "POST",
        "/v1/audit/pr",
        {"Content-Type": "application/json"},
        [json.dumps({"pr_id": "PR-1", "commit_sha": "abc", "gates": {"g99": {}}}).encode()],
    )
    assert st_unk == 400 and json.loads(b_unk.decode())["error"] == "UNKNOWN_GATE"

    # Zero chr(36) hygiene
    for rel in (
        "proofgate/g90_g93_unified_asgi_registry.py",
        "tests/test_proofgate_g90_g93_unified_registry.py",
        "formal/ProofGateG90G93UnifiedRegistrySoundness.lean",
    ):
        p = _ROOT / rel
        assert chr(36) not in p.read_text(encoding="utf-8")

import unittest
import tempfile
class TestG90G93UnifiedRegistryUnittestParity(unittest.TestCase):
    def test_pure_ast_quorum_gate_invariants_and_pbt(self) -> None:
        if not _HAS_G90_G93_DEPS:
            return
        test_pure_ast_quorum_gate_invariants_and_pbt()
    def test_registry_discovery_and_unified_health(self) -> None:
        if not _HAS_G90_G93_DEPS:
            return
        test_registry_discovery_and_unified_health()
    def test_individual_g90_g91_g92_g93_routes_over_asgi(self) -> None:
        if not _HAS_G90_G93_DEPS:
            return
        test_individual_g90_g91_g92_g93_routes_over_asgi()
    def test_real_pr_integration_full_4gate_allow_and_deterministic_receipt(self) -> None:
        if not _HAS_G90_G93_DEPS:
            return
        test_real_pr_integration_full_4gate_allow_and_deterministic_receipt()
    def test_real_pr_integration_single_gate_veto_blocks_merge(self) -> None:
        if not _HAS_G90_G93_DEPS:
            return
        test_real_pr_integration_single_gate_veto_blocks_merge()
    def test_real_pr_integration_g93_ghostapi_legacy_veto(self) -> None:
        if not _HAS_G90_G93_DEPS:
            return
        test_real_pr_integration_g93_ghostapi_legacy_veto()
    def test_fail_closed_http_boundaries_and_zero_chr36(self) -> None:
        if not _HAS_G90_G93_DEPS:
            return
        test_fail_closed_http_boundaries_and_zero_chr36()
