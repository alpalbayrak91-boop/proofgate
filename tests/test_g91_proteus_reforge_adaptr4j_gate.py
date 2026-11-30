"""Pytest suite for ProofGate G91 (Proteus-OT + REFORGE + AdaptR4j + Schur-PSD Vendi)."""
from __future__ import annotations

import ast
import inspect
import math
import pathlib
import random
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from proofgate.g91_proteus_reforge_adaptr4j_gate import (
    REFORGE_STAGES,
    audit_adaptr4j_telemetry_guard,
    audit_proteus_binding_ast,
    audit_reforge_evidence_ledger,
    compute_schur_psd_vendi,
    g91_pure_ast_6ring_gate,
    run_g91_full_audit,
    verify_pure_ast_zero_call,
)


def test_proteus_ot_binding_match_and_mismatch():
    # Real package (snap7), right target (siemens_s7) -> PASS
    src_ok = """
import snap7
client = snap7.client.Client()
client.connect('10.0.0.5', 0, 1)
"""
    res_ok = audit_proteus_binding_ast(src_ok, "siemens_s7")
    assert res_ok.passed is True
    assert res_ok.score == 100
    assert res_ok.mismatches == ()

    # Real package (pycomm3), wrong target (siemens_s7) -> FAIL with inspectable witness
    src_bad = """
from pycomm3 import LogixDriver as PLC
with PLC('10.0.0.5') as drv:
    pass
"""
    res_bad = audit_proteus_binding_ast(src_bad, "siemens_s7")
    assert res_bad.passed is False
    assert res_bad.score == 40
    assert len(res_bad.mismatches) == 1
    w = res_bad.mismatches[0]
    assert w.package == "pycomm3"
    assert w.alias == "PLC"
    assert w.declared_target == "siemens_s7"

    # Unused import does not reach a protocol call -> PASS
    src_unused = "import pycomm3\nx = 42\n"
    res_unused = audit_proteus_binding_ast(src_unused, "siemens_s7")
    assert res_unused.passed is True


def test_reforge_6stage_evidence_ledger():
    full = {st: {"passed": True, "evidence_id": f"ev-{st}-001"} for st in REFORGE_STAGES}
    res_full = audit_reforge_evidence_ledger(full)
    assert res_full.all_stages_verified is True
    assert res_full.single_stage_illusion is False
    assert res_full.score == 100

    # Security-clean & functional-passing but missing equivalence/off_trigger/resource_ppa
    partial = {
        "syntax": {"passed": True, "evidence_id": "ev-syn"},
        "functional": {"passed": True, "evidence_id": "ev-fn"},
        "security": {"passed": True, "evidence_id": "ev-sec"},
    }
    res_part = audit_reforge_evidence_ledger(partial)
    assert res_part.all_stages_verified is False
    assert res_part.single_stage_illusion is True
    assert res_part.score < 60
    assert set(res_part.missing_stages) == {"behavioral_equiv", "off_trigger", "resource_ppa"}


def test_adaptr4j_denominator_and_unit_mismatch():
    # Healthy resilience telemetry
    ok = audit_adaptr4j_telemetry_guard(
        total_requests=1000,
        admitted_requests=990,
        failed_admitted=5,
        unit_factor_ratio=1.0,
        slo_latency_ms=200.0,
        breaker_timeout_ms=350.0,
    )
    assert ok.passed is True
    assert ok.denominator_score >= 60
    assert ok.unit_slo_score >= 60
    assert ok.unit_mismatch_detected is False
    assert ok.slo_breaker_violation is False

    # AdaptR4j paper failure mode: 94% requests rejected, admitted look clean, 100x unit bug
    bad = audit_adaptr4j_telemetry_guard(
        total_requests=1000,
        admitted_requests=60,
        failed_admitted=0,
        unit_factor_ratio=100.0,
        slo_latency_ms=200.0,
        breaker_timeout_ms=2.0,
    )
    assert bad.passed is False
    assert bad.reported_failure_rate == 0.0
    assert bad.true_failure_rate == 0.94
    assert bad.hidden_failure_gap == 0.94
    assert bad.unit_mismatch_detected is True
    assert bad.slo_breaker_violation is True
    assert bad.denominator_score < 60
    assert bad.unit_slo_score == 10


def test_schur_psd_vendi_clones_and_diverse():
    clones = [[1.0, 2.0, 3.0, 4.0]] * 6
    res_clones = compute_schur_psd_vendi(clones)
    assert res_clones.min_eigenvalue >= -1e-9
    assert math.isclose(res_clones.vs_1, 1.0, rel_tol=1e-6)
    assert math.isclose(res_clones.vs_2, 1.0, rel_tol=1e-6)
    assert res_clones.vendi_ring_score < 60

    # 6 orthogonal one-hot AST feature profiles
    diverse = [[1.0 if i == j else 0.0 for j in range(6)] for i in range(6)]
    res_div = compute_schur_psd_vendi(diverse)
    assert res_div.min_eigenvalue >= -1e-9
    assert res_div.vs_2 >= 3.0
    assert res_div.vendi_ring_score >= 70


def test_pure_ast_6ring_gate_invariants_and_pbt():
    meta = verify_pure_ast_zero_call(g91_pure_ast_6ring_gate)
    assert meta["zero_co_names"] is True
    assert meta["co_names"] == ()

    # Verify zero ast.Call, ast.Attribute, ast.Try inside gate body
    src = inspect.getsource(g91_pure_ast_6ring_gate)
    tree = ast.parse(src)
    for node in ast.walk(tree):
        assert not isinstance(node, (ast.Call, ast.Attribute, ast.Try))

    assert g91_pure_ast_6ring_gate(60, 60, 60, 60, 60, 60) == 7000
    assert g91_pure_ast_6ring_gate(80, 80, 80, 80, 80, 80) == 33400
    assert g91_pure_ast_6ring_gate(100, 100, 100, 100, 100, 100) == 69400
    assert g91_pure_ast_6ring_gate(True, 80, 80, 80, 80, 80) == -36000
    assert g91_pure_ast_6ring_gate(80.0, 80, 80, 80, 80, 80) == -32000
    assert g91_pure_ast_6ring_gate(101, 80, 80, 80, 80, 80) == -32000
    assert g91_pure_ast_6ring_gate(59, 80, 80, 80, 80, 80) == -29000

    rng = random.Random(20261129)
    for _ in range(1000):
        r = [rng.randint(60, 99) for _ in range(6)]
        base = g91_pure_ast_6ring_gate(*r)
        assert 7000 <= base <= 69400
        # Cyclic shift & reflection invariance
        assert g91_pure_ast_6ring_gate(r[1], r[2], r[3], r[4], r[5], r[0]) == base
        assert g91_pure_ast_6ring_gate(r[5], r[4], r[3], r[2], r[1], r[0]) == base
        # Unit step >= 180
        step0 = g91_pure_ast_6ring_gate(r[0] + 1, r[1], r[2], r[3], r[4], r[5])
        assert step0 - base >= 180
        # Cyclic mixed Hessian == +2
        h_adj = (
            g91_pure_ast_6ring_gate(r[0] + 1, r[1] + 1, r[2], r[3], r[4], r[5])
            - g91_pure_ast_6ring_gate(r[0] + 1, r[1], r[2], r[3], r[4], r[5])
            - g91_pure_ast_6ring_gate(r[0], r[1] + 1, r[2], r[3], r[4], r[5])
            + base
        )
        assert h_adj == 2
        # Non-adjacent mixed Hessian == 0
        h_non = (
            g91_pure_ast_6ring_gate(r[0] + 1, r[1], r[2] + 1, r[3], r[4], r[5])
            - g91_pure_ast_6ring_gate(r[0] + 1, r[1], r[2], r[3], r[4], r[5])
            - g91_pure_ast_6ring_gate(r[0], r[1], r[2] + 1, r[3], r[4], r[5])
            + base
        )
        assert h_non == 0


def test_full_g91_audit_and_zero_chr36():
    full_stages = {st: {"passed": True, "evidence_id": f"ev-{st}"} for st in REFORGE_STAGES}
    diverse = [[1.0 if i == j else 0.0 for j in range(6)] for i in range(6)]
    receipt = run_g91_full_audit(
        source="import snap7\nc = snap7.client.Client()\n",
        declared_target="siemens_s7",
        stage_evidence=full_stages,
        total_requests=1000,
        admitted_requests=995,
        failed_admitted=2,
        unit_factor_ratio=1.0,
        slo_latency_ms=200.0,
        breaker_timeout_ms=400.0,
        candidate_vectors=diverse,
        lean_integrity_score=100,
    )
    assert receipt["accepted"] is True
    assert receipt["gate_bps"] >= 50000
    assert len(receipt["receipt_sha256"]) == 64

    for rel in (
        "proofgate/g91_proteus_reforge_adaptr4j_gate.py",
        "tests/test_g91_proteus_reforge_adaptr4j_gate.py",
        "formal/ProofGateG91ProteusReforgeAdaptr4jSoundness.lean",
    ):
        p = ROOT / rel
        assert chr(36) not in p.read_text(encoding="utf-8")
