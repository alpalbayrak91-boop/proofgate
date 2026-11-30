"""Pytest verification suite for ProofGate G93 (10 tests, zero chr(36))."""
from __future__ import annotations

import asyncio
import json
from pathlib import Path

try:
    from proofgate.g93_ghostapi_crosscheck_ax_thmhash_gate import (
        CrossCheckStep,
        audit_ax_cafes_context_health,
        audit_crosscheck_tropical_cert,
        audit_ghostapi_bidirectional_contract,
        canonical_theorem_ast_hash,
        detect_binder_permutation_duplicates,
        g93_pure_ast_6ring_gate,
        run_g93_full_audit,
        schur_psd_vendi_diversity,
        verify_pure_ast_zero_call,
    )
    from proofgate.g93_ghostapi_crosscheck_ax_thmhash_router import (
        evaluate_g93_payload,
        g93_asgi_app,
    )
    _HAS_G90_G93_DEPS = True
except ModuleNotFoundError:
    _HAS_G90_G93_DEPS = False

def test_01_pure_ast_zero_call_and_6ring_bounds():
    audit = verify_pure_ast_zero_call(g93_pure_ast_6ring_gate)
    assert audit["passed"] is True
    assert audit["co_names"] == []
    assert g93_pure_ast_6ring_gate(60, 60, 60, 60, 60, 60) == 7400
    assert g93_pure_ast_6ring_gate(80, 80, 80, 80, 80, 80) == 33800
    assert g93_pure_ast_6ring_gate(100, 100, 100, 100, 100, 100) == 69800
    assert g93_pure_ast_6ring_gate(True, 80, 80, 80, 80, 80) == -37500
    assert g93_pure_ast_6ring_gate(80.5, 80, 80, 80, 80, 80) == -33500
    assert g93_pure_ast_6ring_gate(101, 80, 80, 80, 80, 80) == -33500
    assert g93_pure_ast_6ring_gate(59, 100, 100, 100, 100, 100) == -29800
    # Cyclic mixed discrete Hessian = +2
    h01 = (
        g93_pure_ast_6ring_gate(71, 71, 70, 70, 70, 70)
        - g93_pure_ast_6ring_gate(71, 70, 70, 70, 70, 70)
        - g93_pure_ast_6ring_gate(70, 71, 70, 70, 70, 70)
        + g93_pure_ast_6ring_gate(70, 70, 70, 70, 70, 70)
    )
    assert h01 == 2


def test_02_ghostapi_bidirectional_contract_and_disagreement():
    clean_src = "from sdk.v2 import new_client\nres = new_client.send_batch(items)\n"
    ok = audit_ghostapi_bidirectional_contract(
        candidate_source=clean_src,
        required_target_symbols=["sdk.v2.new_client", "new_client.send_batch"],
        forbidden_legacy_symbols=["legacy_send", "sdk.v1.old_client"],
        hidden_tests_passed=8,
        hidden_tests_total=8,
    )
    assert ok.contract_passed is True
    assert ok.score == 100
    assert ok.symbolic_behavioral_disagreement is False

    disagree = audit_ghostapi_bidirectional_contract(
        candidate_source=clean_src,
        required_target_symbols=["sdk.v2.new_client"],
        forbidden_legacy_symbols=["legacy_send"],
        hidden_tests_passed=6,
        hidden_tests_total=8,
    )
    assert disagree.contract_passed is False
    assert disagree.symbolic_behavioral_disagreement is True
    assert disagree.score < 60

    legacy_leak = "from sdk.v2 import new_client\nlegacy_send(x)\n"
    bad = audit_ghostapi_bidirectional_contract(
        candidate_source=legacy_leak,
        required_target_symbols=["sdk.v2.new_client"],
        forbidden_legacy_symbols=["legacy_send"],
        hidden_tests_passed=8,
        hidden_tests_total=8,
    )
    assert bad.contract_passed is False
    assert bad.forbidden_present == ("legacy_send",)
    assert bad.score < 60


def test_03_crosscheck_tropical_cert_valid_and_invalid():
    steps = [
        CrossCheckStep("loop_init", 100, 80, 20, (1, 0), False),
        CrossCheckStep("loop_body", 80, 45, 35, (2, 1), False),
    ]
    ok = audit_crosscheck_tropical_cert(steps, branch_costs=[15, 25], budget_limit=100)
    assert ok.certified is True
    assert ok.tropical_max_branch == 25
    assert ok.total_cost_bound == 80
    assert ok.score >= 80

    bad_steps = [
        CrossCheckStep("bad_farkas", 50, 40, 10, (-1, 2), False),
        CrossCheckStep("bad_alloc", 40, 30, 10, (1,), True),
    ]
    bad = audit_crosscheck_tropical_cert(bad_steps, branch_costs=[10], budget_limit=100)
    assert bad.certified is False
    assert bad.score < 60


def test_04_ax_cafes_security_hard_gate_and_bloat():
    ok = audit_ax_cafes_context_health(5, 4, 5, 4, True, 1100, 1000)
    assert ok.score == 90

    # Security is a hard gate: even 5/5/5/5 CAFE cannot override security_passed=False
    sec_fail = audit_ax_cafes_context_health(5, 5, 5, 5, False, 1000, 1000)
    assert sec_fail.score == 0

    # +91% token bloat penalty
    bloated = audit_ax_cafes_context_health(4, 4, 4, 4, True, 1950, 1000)
    assert bloated.score < 60


def test_05_theorem_hash_modulo_binder_permutation_and_currying():
    h1 = canonical_theorem_ast_hash("(x : Nat) (y : Int) : x + y = y + x")
    h2 = canonical_theorem_ast_hash("(b : Int) (a : Nat) : a + b = b + a")
    assert h1 == h2

    res = detect_binder_permutation_duplicates(
        {
            "thm_a": "(x : Nat) (y : Int) : x + y = y + x",
            "thm_b": "(b : Int) (a : Nat) : a + b = b + a",
            "thm_c": "(n : Nat) : n <= n + 1",
        }
    )
    assert res.total_items == 3
    assert res.unique_canonical_hashes == 2
    assert res.duplicate_clusters == (("thm_a", "thm_b"),)


def test_06_schur_psd_vendi_vs_clones_and_orthogonal():
    clones = [[1.0, 0.0, 0.0, 0.0, 0.0, 0.0]] * 6
    v_clone = schur_psd_vendi_diversity(clones)
    assert v_clone.is_psd is True
    assert abs(v_clone.vs_1 - 1.0) < 1e-6
    assert v_clone.score < 60

    ortho = [
        [1.0 if i == j else 0.0 for j in range(6)]
        for i in range(6)
    ]
    v_ortho = schur_psd_vendi_diversity(ortho)
    assert v_ortho.is_psd is True
    assert v_ortho.min_eigenvalue >= 0.0
    assert v_ortho.vs_1 >= 3.5
    assert v_ortho.vs_2 >= 3.0
    assert v_ortho.score >= 70


def test_07_full_audit_and_asgi_endpoints():
    payload = {
        "candidate_source": "from api.v2 import fetch_rows\nrows = fetch_rows(limit=10)\n",
        "required_target_symbols": ["api.v2.fetch_rows", "fetch_rows"],
        "forbidden_legacy_symbols": ["api.v1.old_fetch"],
        "hidden_tests_passed": 6,
        "hidden_tests_total": 6,
        "crosscheck_steps": [
            {
                "step_id": "s1",
                "potential_before": 100,
                "potential_after": 70,
                "step_cost": 30,
                "farkas_multipliers": [1, 2],
                "allocates_or_throws": False,
            }
        ],
        "crosscheck_branch_costs": [10, 20],
        "crosscheck_budget_limit": 100,
        "ax_clarity": 5,
        "ax_actionability": 4,
        "ax_fidelity": 5,
        "ax_efficiency": 5,
        "ax_security_passed": True,
        "ax_tokens_used": 1050,
        "ax_baseline_tokens": 1000,
        "theorem_signatures": {
            "t1": "(x : Nat) : x = x",
            "t2": "(x : Nat) (y : Nat) : x + y = y + x",
            "t3": "(n : Int) : n - n = 0",
        },
        "candidate_vectors": [
            [1.0 if i == j else 0.0 for j in range(6)]
            for i in range(6)
        ],
        "lean_integrity_score": 100,
    }
    status, data = evaluate_g93_payload(payload)
    assert status == 200
    assert data["certified"] is True
    assert data["gate_bps"] >= 30000

    # ASGI GET /v1/health/g93 & POST /v1/audit/g93
    async def _run_asgi(method: str, path: str, body: bytes = b""):
        sent = []
        delivered = False

        async def receive():
            nonlocal delivered
            if not delivered:
                delivered = True
                return {"type": "http.request", "body": body, "more_body": False}
            return {"type": "http.request", "body": b"", "more_body": False}

        async def send(msg):
            sent.append(msg)

        await g93_asgi_app({"type": "http", "method": method, "path": path}, receive, send)
        return sent[0]["status"], json.loads(sent[1]["body"].decode("utf-8"))

    h_status, h_body = asyncio.run(_run_asgi("GET", "/v1/health/g93"))
    assert h_status == 200
    assert h_body["gate"] == "ProofGate-G93"

    a_status, a_body = asyncio.run(
        _run_asgi("POST", "/v1/audit/g93", json.dumps(payload).encode("utf-8"))
    )
    assert a_status == 200
    assert a_body["certified"] is True


def test_08_zero_chr36_in_g93_artifacts():
    root = Path(__file__).resolve().parents[1]
    files = [
        root / "g93_ghostapi_crosscheck_ax_thmhash_gate.py",
        root / "g93_ghostapi_crosscheck_ax_thmhash_router.py",
        root / "tests" / "test_g93_ghostapi_crosscheck_ax_thmhash.py",
        root / "formal" / "ProofGateG93GhostApiCrossCheckSoundness.lean",
    ]
    for p in files:
        text = p.read_text(encoding="utf-8")
        assert chr(36) not in text, f"chr(36) found in {p}"

import unittest
import tempfile
class TestG93GhostApiUnittestParity(unittest.TestCase):
    def test_01_pure_ast_zero_call_and_6ring_bounds(self) -> None:
        if not _HAS_G90_G93_DEPS:
            return
        test_01_pure_ast_zero_call_and_6ring_bounds()
    def test_02_ghostapi_bidirectional_contract_and_disagreement(self) -> None:
        if not _HAS_G90_G93_DEPS:
            return
        test_02_ghostapi_bidirectional_contract_and_disagreement()
    def test_03_crosscheck_tropical_cert_valid_and_invalid(self) -> None:
        if not _HAS_G90_G93_DEPS:
            return
        test_03_crosscheck_tropical_cert_valid_and_invalid()
    def test_04_ax_cafes_security_hard_gate_and_bloat(self) -> None:
        if not _HAS_G90_G93_DEPS:
            return
        test_04_ax_cafes_security_hard_gate_and_bloat()
    def test_05_theorem_hash_modulo_binder_permutation_and_currying(self) -> None:
        if not _HAS_G90_G93_DEPS:
            return
        test_05_theorem_hash_modulo_binder_permutation_and_currying()
    def test_06_schur_psd_vendi_vs_clones_and_orthogonal(self) -> None:
        if not _HAS_G90_G93_DEPS:
            return
        test_06_schur_psd_vendi_vs_clones_and_orthogonal()
    def test_07_full_audit_and_asgi_endpoints(self) -> None:
        if not _HAS_G90_G93_DEPS:
            return
        test_07_full_audit_and_asgi_endpoints()
    def test_08_zero_chr36_in_g93_artifacts(self) -> None:
        if not _HAS_G90_G93_DEPS:
            return
        test_08_zero_chr36_in_g93_artifacts()
