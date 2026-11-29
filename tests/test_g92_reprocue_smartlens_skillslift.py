"""Comprehensive pytest suite for ProofGate G92 gate & ASGI 3.0 router."""
from __future__ import annotations

import asyncio
import json
import math
from typing import Any, Dict, List

from proofgate.g92_reprocue_smartlens_skillslift_gate import (
    ReproCueStep,
    audit_reprocue_fsm_trace,
    audit_skillsbench_lift_guard,
    audit_smartlens_skill_delta,
    audit_swe_abs_patch_resistance,
    compute_schur_psd_vendi,
    g92_pure_ast_6ring_gate,
    run_g92_full_audit,
    select_category_partition_subset,
    verify_pure_ast_zero_call,
)
from proofgate.g92_reprocue_smartlens_skillslift_router import (
    MAX_BODY_BYTES,
    g92_asgi_app,
)


DIVERSE_6 = [
    [1.0, 0.0, 0.0, 0.0, 0.0, 0.0],
    [0.0, 1.0, 0.0, 0.0, 0.0, 0.0],
    [0.0, 0.0, 1.0, 0.0, 0.0, 0.0],
    [0.0, 0.0, 0.0, 1.0, 0.0, 0.0],
    [0.0, 0.0, 0.0, 0.0, 1.0, 0.0],
    [0.0, 0.0, 0.0, 0.0, 0.0, 1.0],
]

CLONES_6 = [[1.0, 2.0, 3.0, 4.0, 5.0, 6.0] for _ in range(6)]

CLEAN_PATCH = """import math

def compute_norm(xs: list) -> float:
    return math.sqrt(sum(x * x for x in xs))
"""

UNSEEN_PATCH = """import asyncio
import contextlib

@contextlib.asynccontextmanager
async def worker(items: list) -> None:
    vals = [x for x in items]
    fn = lambda y: y + 1
    await asyncio.sleep(0)
    yield fn(len(vals))
"""


def _run_asgi(method: str, path: str, body: bytes = b"") -> Dict[str, Any]:
    sent: List[Dict[str, Any]] = []
    delivered = {"done": False}

    async def receive() -> Dict[str, Any]:
        if not delivered["done"]:
            delivered["done"] = True
            return {"type": "http.request", "body": body, "more_body": False}
        return {"type": "http.request", "body": b"", "more_body": False}

    async def send(msg: Dict[str, Any]) -> None:
        sent.append(msg)

    scope = {"type": "http", "method": method, "path": path, "headers": []}
    asyncio.run(g92_asgi_app(scope, receive, send))
    status = sent[0]["status"]
    payload = json.loads(sent[1]["body"].decode("utf-8"))
    return {"status": status, "json": payload}


def test_reprocue_fsm_accepts_runnable_poc_and_rejects_textual_only() -> None:
    edges = {"init": ["mount"], "mount": ["trigger_kasan"]}
    steps = [
        ReproCueStep("init", "mount", "mount_ext4", ("CAP_SYS_ADMIN",), ("CAP_SYS_ADMIN",), 0),
        ReproCueStep("mount", "trigger_kasan", "ioctl_fuzz", ("KASAN",), ("KASAN",), 0),
    ]
    ok = audit_reprocue_fsm_trace("ext4", "init", "trigger_kasan", edges, steps, True)
    assert ok.poc_runnable is True
    assert ok.score == 100

    textual = audit_reprocue_fsm_trace("ext4", "init", "trigger_kasan", edges, [], False)
    assert textual.textual_only_rejected is True
    assert textual.poc_runnable is False
    assert textual.score < 60


def test_skillsbench_permutation_null_and_placeholder_guard() -> None:
    clean = audit_skillsbench_lift_guard(
        observed_lift_pp=14.2,
        perm_null_upper_pp=5.0,
        runs_per_cell=8,
        placeholder_skills_count=0,
        grader_dependent_tasks=0,
        harness_injected_skills=0,
    )
    assert clean.passed is True
    assert clean.score >= 80

    # Shuffled-label gating illusion (+4..7 pp) & <=3 runs per cell must fail
    illusion = audit_skillsbench_lift_guard(
        observed_lift_pp=5.5,
        perm_null_upper_pp=6.2,
        runs_per_cell=3,
        placeholder_skills_count=4,
        grader_dependent_tasks=2,
        harness_injected_skills=48,
    )
    assert illusion.spurious_gating_flag is True
    assert illusion.passed is False
    assert illusion.score < 60


def test_smartlens_skill_delta_and_swe_abs_plausible_patch_resistance() -> None:
    known = ["import:math", "feature:type_annotation"]
    low_risk = audit_smartlens_skill_delta(CLEAN_PATCH, known, ai_line_share=0.5, file_churn_count=2)
    assert low_risk.passed is True
    assert low_risk.unseen_ratio == 0.0
    assert low_risk.score == 100

    high_risk = audit_smartlens_skill_delta(UNSEEN_PATCH, known, ai_line_share=0.95, file_churn_count=12)
    assert high_risk.passed is False
    assert high_risk.unseen_ratio > 0.7
    assert high_risk.score < 60

    # Plausible-but-wrong patch passes base tests but fails strengthened SWE-ABS tests
    plausible_wrong = audit_swe_abs_patch_resistance(True, 7, 10)
    assert plausible_wrong.plausible_but_wrong_detected is True
    assert plausible_wrong.passed is False
    assert plausible_wrong.score < 60

    verified = audit_swe_abs_patch_resistance(True, 10, 10)
    assert verified.passed is True
    assert verified.score == 100


def test_category_partition_selector_and_schur_psd_vendi() -> None:
    items = [
        {"id": "t1", "category": "net"},
        {"id": "t2", "category": "net"},
        {"id": "t3", "category": "fs"},
        {"id": "t4", "category": "mm"},
    ]
    picked = select_category_partition_subset(items, budget=3)
    assert picked == ["t3", "t4", "t1"]

    v_div = compute_schur_psd_vendi(DIVERSE_6)
    assert v_div.min_eigenvalue >= -1e-9
    assert v_div.vs_2 >= 3.0
    assert v_div.vendi_ring_score >= 90

    v_clone = compute_schur_psd_vendi(CLONES_6)
    assert v_clone.min_eigenvalue >= -1e-9
    assert abs(v_clone.vs_2 - 1.0) < 1e-6
    assert v_clone.vendi_ring_score == 0


def test_pure_ast_zero_call_and_supermodular_invariants() -> None:
    meta = verify_pure_ast_zero_call(g92_pure_ast_6ring_gate)
    assert meta["zero_co_names"] is True
    assert meta["co_names"] == ()

    assert g92_pure_ast_6ring_gate(True, 80, 80, 80, 80, 80) == -37000
    assert g92_pure_ast_6ring_gate(None, 80, 80, 80, 80, 80) == -33000
    assert g92_pure_ast_6ring_gate(math.nan, 80, 80, 80, 80, 80) == -33000
    assert g92_pure_ast_6ring_gate(59, 100, 100, 100, 100, 100) == -29500
    assert g92_pure_ast_6ring_gate(60, 60, 60, 60, 60, 60) == 7200
    assert g92_pure_ast_6ring_gate(100, 100, 100, 100, 100, 100) == 69600

    # Cyclic mixed discrete Hessian = +2 bps
    h01 = (
        g92_pure_ast_6ring_gate(71, 71, 70, 70, 70, 70)
        - g92_pure_ast_6ring_gate(71, 70, 70, 70, 70, 70)
        - g92_pure_ast_6ring_gate(70, 71, 70, 70, 70, 70)
        + g92_pure_ast_6ring_gate(70, 70, 70, 70, 70, 70)
    )
    assert h01 == 2


def test_g92_asgi_router_end_to_end() -> None:
    health = _run_asgi("GET", "/v1/health/g92")
    assert health["status"] == 200
    assert health["json"]["pure_ast_audit"]["zero_co_names"] is True

    payload = {
        "subsystem": "ext4",
        "initial_state": "init",
        "target_trigger_state": "trigger_kasan",
        "allowed_edges": {"init": ["mount"], "mount": ["trigger_kasan"]},
        "reprocue_steps": [
            {"from_state": "init", "to_state": "mount", "action": "m", "required_env": ["CAP"], "observed_env": ["CAP"], "exit_code": 0},
            {"from_state": "mount", "to_state": "trigger_kasan", "action": "t", "required_env": ["KASAN"], "observed_env": ["KASAN"], "exit_code": 0},
        ],
        "has_runnable_poc": True,
        "observed_lift_pp": 14.5,
        "perm_null_upper_pp": 4.5,
        "runs_per_cell": 8,
        "placeholder_skills_count": 0,
        "grader_dependent_tasks": 0,
        "harness_injected_skills": 0,
        "patch_source": CLEAN_PATCH,
        "developer_known_skills": ["import:math", "feature:type_annotation"],
        "ai_line_share": 0.4,
        "file_churn_count": 2,
        "base_tests_passed": True,
        "strengthened_tests_passed": 10,
        "strengthened_tests_total": 10,
        "candidate_vectors": DIVERSE_6,
        "lean_integrity_score": 100,
        "category_items": [{"id": "a", "category": "c1"}, {"id": "b", "category": "c2"}],
        "category_budget": 2,
    }
    res = _run_asgi("POST", "/v1/audit/g92", json.dumps(payload).encode("utf-8"))
    assert res["status"] == 200
    assert res["json"]["accepted"] is True
    assert res["json"]["gate_bps"] >= 60000
    assert res["json"]["selected_tasks"] == ["a", "b"]

    # Oversized body -> 413
    big = _run_asgi("POST", "/v1/audit/g92", b"x" * (MAX_BODY_BYTES + 1))
    assert big["status"] == 413

    # Unknown path -> 404
    nf = _run_asgi("GET", "/v1/unknown")
    assert nf["status"] == 404
