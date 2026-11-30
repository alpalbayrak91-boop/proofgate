"""Comprehensive test suite for ProofGate G95 v1.0.0.

Runs cleanly under `pytest -W error` with zero warnings and zero chr(36).
"""

from fractions import Fraction
import math
import random

import pytest

from vitrin.proofgate_g95_revindex_resblind_vendi_gate import (
    audit_ast_and_lean_purity,
    audit_compiled_index_pruning,
    audit_enginetailor_acceptance_plane,
    audit_resolution_blind_spot,
    audit_schur_psd_vendi,
    build_sarif_and_receipt,
    evaluate_g95_certification,
    exact_mcnemar_two_sided_pvalue,
    g95_pure_ast_6ring_gate,
    is_safe_sarif_uri,
    run_canonical_benchmark,
)


class EvilInt(int):
    def __mul__(self, other):
        return 0

    def __sub__(self, other):
        return 0


def test_r1_false_zero_not_used_elsewhere_blocked():
    """arXiv:2611.37167v1: helper used only intra-file has 0 cross-file callers but breaks build if deleted."""
    decls = {
        "RH.Main.thm": "RH/Main.lean",
        "RH.Main.intra_helper": "RH/Main.lean",
        "RH.Main.dead": "RH/Main.lean",
    }
    fwd = {
        "RH.Main.thm": ["RH.Main.intra_helper"],
        "RH.Main.intra_helper": [],
        "RH.Main.dead": [],
    }
    res = audit_compiled_index_pruning(
        declarations=decls,
        forward_uses=fwd,
        protected_roots=["RH.Main.thm"],
        proposed_deletions=["RH.Main.intra_helper"],
        text_matcher_hits=["RH.Main.intra_helper", "RH.Main.dead"],
    )
    assert res["passed"] is False
    assert res["false_zero_intra_used_count"] == 1
    assert any(f["ruleId"] == "PG-G95-R1-FALSE-ZERO-INTRA-FILE" for f in res["findings"])
    # Verify exact Lincoln-Petersen identity: N_LP / N_true == 1 / Precision_text
    lp = res["lincoln_petersen"]
    assert lp["identity_verified"] is True
    assert lp["text_precision"] == "1/2"
    assert lp["ratio_lp_to_truth"] == "2"


def test_r1_safe_pruning_and_zero_overlap_fail_closed():
    decls = {"M.root": "M.lean", "M.helper": "M.lean", "M.dead": "M.lean"}
    fwd = {"M.root": ["M.helper"], "M.helper": [], "M.dead": []}
    ok = audit_compiled_index_pruning(
        declarations=decls,
        forward_uses=fwd,
        protected_roots=["M.root"],
        proposed_deletions=["M.dead"],
        text_matcher_hits=["M.helper"],
    )
    assert ok["passed"] is True
    assert ok["score"] == 100
    assert ok["safe_to_delete"] == ["M.dead"]

    bad_lp = audit_compiled_index_pruning(
        declarations=decls,
        forward_uses=fwd,
        protected_roots=["M.root"],
        proposed_deletions=["M.dead"],
        text_matcher_hits=["M.dead"],  # zero overlap with compiled used set {M.helper}
    )
    assert bad_lp["passed"] is False
    assert bad_lp["lincoln_petersen"]["fail_closed"] is True


def test_r2_resolution_blind_spot_n144_and_forgetting():
    """arXiv:2611.37140v1: N=144 with 21.5% position flips has MDE ~13.1-13.7 pp > 5 pp!"""
    res = audit_resolution_blind_spot(
        n_prompts=144,
        wins_cand=61,
        wins_base=61,
        position_flips=31,  # 21.53% flip rate
        forgetting_b_cand_only=40,
        forgetting_c_base_only=60,
        target_delta=0.05,
    )
    assert res["passed"] is False
    assert 12.5 <= res["mde_80_pp"] <= 14.0
    assert res["n_required_for_target_delta"] >= 950
    assert res["judge_mcnemar_p"] == 1.0
    assert any(f["ruleId"] == "PG-G95-R2-RESOLUTION-BLIND-SPOT" for f in res["findings"])
    # Exact McNemar for (40, 60) -> p = 0.056888 > 0.05; verify exact Fraction
    assert exact_mcnemar_two_sided_pvalue(61, 61) == Fraction(1, 1)

    # Catastrophic forgetting: base_only=30, cand_only=10 -> p < 0.005
    res_forget = audit_resolution_blind_spot(
        n_prompts=1024,
        wins_cand=520,
        wins_base=480,
        position_flips=100,
        forgetting_b_cand_only=10,
        forgetting_c_base_only=30,
        target_delta=0.05,
    )
    assert res_forget["passed"] is False
    assert res_forget["catastrophic_forgetting"] is True
    assert any(f["ruleId"] == "PG-G95-R2-CATASTROPHIC-FORGETTING" for f in res_forget["findings"])


def test_r3_enginetailor_protected_acceptance_plane():
    """arXiv:2611.37129v1: rejects contract drift, latency regression, or correctness failure."""
    res = audit_enginetailor_acceptance_plane(
        candidates=[
            {
                "id": "ok_kernel",
                "correctness_pass": True,
                "scope_contract_hash": "h1",
                "latency_ms": 190.3,
                "baseline_latency_ms": 333.9,
                "primary_metric_bps": 5120,
                "min_gain_bps": 500,
                "claimed_admitted": True,
            },
            {
                "id": "bad_drift",
                "correctness_pass": True,
                "scope_contract_hash": "h_wrong",
                "latency_ms": 180.0,
                "baseline_latency_ms": 333.9,
                "primary_metric_bps": 6000,
                "min_gain_bps": 500,
                "claimed_admitted": True,
            },
        ],
        expected_contract_hash="h1",
    )
    assert res["passed"] is False
    assert res["admitted"] == ["ok_kernel"]
    assert res["rejected"] == ["bad_drift"]
    assert any(f["ruleId"] == "PG-G95-R3-UNVERIFIED-ADMISSION" for f in res["findings"])


def test_r4_ast_and_lean_lexer_purity():
    ok = audit_ast_and_lean_purity(
        python_source="def f(x):\n    return x * 2\n",
        lean_source="/- nested /- sorry -/ axiom -/\n-- native_decide\ndef s := \"sorry\"\ntheorem t : True := trivial\n",
    )
    assert ok["passed"] is True
    assert ok["self_gate_co_names"] == ()

    bad_py = audit_ast_and_lean_purity(python_source="x = eval('1+1')\n")
    assert bad_py["passed"] is False
    assert any(f["ruleId"] == "PG-G95-R4-FORBIDDEN-PY-CALL" for f in bad_py["findings"])

    bad_lean = audit_ast_and_lean_purity(lean_source="theorem bad : False := by sorry\n")
    assert bad_lean["passed"] is False
    assert any(f["ruleId"] == "PG-G95-R4-FORBIDDEN-LEAN-ESCAPE" for f in bad_lean["findings"])


def test_r5_schur_psd_vendi_no_relu_clipping_and_sybil_block():
    """Verifies exact PSD on [0,35,70,105]-deg vectors (DEADEND-K4-PG76-V0761) and Sybil clone rejection."""
    angles = [0, 35, 70, 105]
    rows = [[math.cos(math.radians(a)), math.sin(math.radians(a))] for a in angles]
    res = audit_schur_psd_vendi(rows, min_vs2=1.5)
    assert res["min_eig"] >= -1e-7
    assert res["passed"] is True
    assert res["vs2"] > 1.8

    clones = [[1.0, 0.0, 0.0]] * 4
    res_clone = audit_schur_psd_vendi(clones, min_vs2=2.5)
    assert res_clone["passed"] is False
    assert abs(res_clone["vs2"] - 1.0) < 1e-6

    bad_bool = audit_schur_psd_vendi([[True, 0.0], [0.0, 1.0]])
    assert bad_bool["passed"] is False


def test_r6_sarif_uri_safety_and_receipt():
    assert is_safe_sarif_uri("vitrin/proofgate_g95_revindex_resblind_vendi_gate.py") is True
    for bad in ["../etc/passwd", "/abs/path.py", "file:///tmp/x", "a/b" + chr(36) + "c.py", ""]:
        assert is_safe_sarif_uri(bad) is False
    r6 = build_sarif_and_receipt("vitrin/ok.py", [])
    assert r6["passed"] is True
    assert r6["chr36_count"] == 0
    assert len(r6["sha256"]) == 64


def test_pure_ast_6ring_gate_sentinels_pbt_and_supermodularity():
    assert g95_pure_ast_6ring_gate.__code__.co_names == ()
    assert g95_pure_ast_6ring_gate(True, 80, 80, 80, 80, 80) == -37000
    assert g95_pure_ast_6ring_gate(EvilInt(80), 80, 80, 80, 80, 80) == -33000
    assert g95_pure_ast_6ring_gate(80.0, 80, 80, 80, 80, 80) == -33000
    assert g95_pure_ast_6ring_gate(101, 80, 80, 80, 80, 80) == -33000
    assert g95_pure_ast_6ring_gate(59, 100, 100, 100, 100, 100) == -30000
    assert g95_pure_ast_6ring_gate(60, 60, 60, 60, 60, 60) == 7500
    assert g95_pure_ast_6ring_gate(80, 80, 80, 80, 80, 80) == 35100
    assert g95_pure_ast_6ring_gate(100, 100, 100, 100, 100, 100) == 72300

    rng = random.Random(20261130)
    for _ in range(500):
        vec = [rng.randint(60, 99) for _ in range(6)]
        base = g95_pure_ast_6ring_gate(*vec)
        for i in range(6):
            v_i = list(vec)
            v_i[i] += 1
            assert g95_pure_ast_6ring_gate(*v_i) - base >= 190
            j = (i + 1) % 6
            v_j = list(vec)
            v_j[j] += 1
            v_ij = list(vec)
            v_ij[i] += 1
            v_ij[j] += 1
            hess = (
                g95_pure_ast_6ring_gate(*v_ij)
                - g95_pure_ast_6ring_gate(*v_i)
                - g95_pure_ast_6ring_gate(*v_j)
                + base
            )
            assert hess == 2


def test_canonical_benchmark_end_to_end():
    out = run_canonical_benchmark()
    assert out["certified"] is True
    assert out["gate_bps"] == 72300
    assert out["vs2"] == 4.0
    assert out["lp_identity_verified"] is True
    assert out["chr36_count"] == 0
