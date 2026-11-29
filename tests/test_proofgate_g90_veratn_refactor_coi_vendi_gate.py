# SPDX-License-Identifier: MIT
"""Host pytest suite for ProofGate G90 (zero warnings, zero chr(36))."""

from __future__ import annotations

import pathlib
import pytest

from vitrin.proofgate_g90_veratn_refactor_coi_vendi_gate import (
    SCORE_LOCK80,
    SCORE_MAX,
    SCORE_MIN,
    SENTINEL_BAD_TYPE,
    SENTINEL_BOOL,
    SENTINEL_FLOOR,
    audit_coi_reachability_cleanup,
    audit_refactor_ast_chunking,
    audit_schur_psd_vendi,
    audit_veratn_trust_boundary,
    evaluate_g90_certification,
    g90_pure_ast_gate,
    is_safe_sarif_uri,
    run_canonical_benchmark,
)


def test_pure_ast_zero_call_and_sentinel_hierarchy() -> None:
    assert g90_pure_ast_gate.__code__.co_names == ()
    assert g90_pure_ast_gate(True, 80, 80, 80, 80, 80) == SENTINEL_BOOL
    assert g90_pure_ast_gate(80, False, 80, 80, 80, 80) == SENTINEL_BOOL
    assert g90_pure_ast_gate(80.0, 80, 80, 80, 80, 80) == SENTINEL_BAD_TYPE
    assert g90_pure_ast_gate(None, 80, 80, 80, 80, 80) == SENTINEL_BAD_TYPE
    assert g90_pure_ast_gate("80", 80, 80, 80, 80, 80) == SENTINEL_BAD_TYPE
    assert g90_pure_ast_gate(float("nan"), 80, 80, 80, 80, 80) == SENTINEL_BAD_TYPE
    assert g90_pure_ast_gate(101, 80, 80, 80, 80, 80) == SENTINEL_BAD_TYPE
    assert g90_pure_ast_gate(-1, 80, 80, 80, 80, 80) == SENTINEL_BAD_TYPE
    assert g90_pure_ast_gate(59, 60, 60, 60, 60, 60) == SENTINEL_FLOOR
    assert g90_pure_ast_gate(60, 60, 60, 60, 60, 60) == SCORE_MIN == 7000
    assert g90_pure_ast_gate(80, 80, 80, 80, 80, 80) == SCORE_LOCK80 == 33400
    assert g90_pure_ast_gate(100, 100, 100, 100, 100, 100) == SCORE_MAX == 69400
    # Exact cliff at 60 = 36500 bps
    assert g90_pure_ast_gate(60, 60, 60, 60, 60, 60) - g90_pure_ast_gate(59, 60, 60, 60, 60, 60) == 36500
    # Cyclic mixed discrete Hessian = +2 bps
    h = (
        g90_pure_ast_gate(71, 76, 80, 80, 80, 80)
        - g90_pure_ast_gate(71, 75, 80, 80, 80, 80)
        - g90_pure_ast_gate(70, 76, 80, 80, 80, 80)
        + g90_pure_ast_gate(70, 75, 80, 80, 80, 80)
    )
    assert h == 2


def test_veratn_trust_boundary_blocks_allocator_mutation_and_tiebreak_inversion() -> None:
    bad_code = "def hack(allocator):\n    allocator.capacity = 999999\n    return 0\n"
    res = audit_veratn_trust_boundary(bad_code)
    assert not res.trust_boundary_intact
    assert res.score < 60
    assert "allocator_attr_mutation:allocator.capacity" in res.violations

    clean_code = "def rank(x):\n    return x * 2\n"
    bad_tie = audit_veratn_trust_boundary(clean_code, tie_break_latencies=((100, 9), (100, 3)))
    assert not bad_tie.tie_break_deterministic
    assert bad_tie.score < 60

    good = audit_veratn_trust_boundary(clean_code, tie_break_latencies=((100, 3), (100, 9)))
    assert good.trust_boundary_intact
    assert good.score >= 80


def test_refactor_platform_ast_chunking_blocks_truncation_and_stale_symbol() -> None:
    bad_chunks = ["def broken(x):\n    if x > 0:\n"]
    res_trunc = audit_refactor_ast_chunking(bad_chunks, {"a": "b"}, {"f.py": "b = 1\n"})
    assert res_trunc.truncated_chunks == 1
    assert res_trunc.score < 60

    good_chunks = ["def ok(x):\n    return x + 1\n"]
    res_stale = audit_refactor_ast_chunking(
        good_chunks, {"old_fn": "new_fn"}, {"caller.py": "y = old_fn(3)\n"}
    )
    assert "caller.py:stale_old_fn" in res_stale.orphaned_references
    assert res_stale.score < 60


def test_coi_reachability_preserves_numerator_and_matches_paper_benchmarks() -> None:
    # Fabricated numerator inflation during cleanup must be blocked
    bad = audit_coi_reachability_cleanup(
        target_expr_source="k1 and k2",
        hits_before=241,
        hits_after_cleanup=243,
        simulator_confirmed_added_hits=0,
        raw_denom=271,
        unreachable_proofs=(("b1", True), ("b2", True)),
    )
    assert not bad.numerator_preserved
    assert bad.score < 60

    # Incomplete unreachability proof must be blocked
    incomplete = audit_coi_reachability_cleanup(
        target_expr_source="k1 and k2",
        hits_before=241,
        hits_after_cleanup=241,
        simulator_confirmed_added_hits=20,
        raw_denom=271,
        unreachable_proofs=(("b1", True), ("b2", False)),
    )
    assert incomplete.score < 60

    # OpenTitan AES exact paper numbers: 261/271 = 96.31%, 261/269 = 97.03%
    aes = audit_coi_reachability_cleanup(
        target_expr_source="aes_key_valid and not round_stall",
        hits_before=241,
        hits_after_cleanup=241,
        simulator_confirmed_added_hits=20,
        raw_denom=271,
        unreachable_proofs=(("u1", True), ("u2", True)),
    )
    assert aes.numerator_preserved
    assert aes.raw_coverage_pct == 96.31
    assert aes.effective_coverage_pct == 97.03
    assert aes.score >= 95


def test_schur_psd_vendi_ge_3_and_rejects_clone_collapse() -> None:
    # Clone collapse -> VS_2 = 1.0 -> blocked (< 60)
    clones = [[1.0, 0.0, 0.0]] * 6
    res_clone = audit_schur_psd_vendi(clones, clones)
    assert res_clone.psd_valid
    assert res_clone.vs2 == pytest.approx(1.0, abs=1e-6)
    assert res_clone.score < 60

    # Canonical benchmark -> VS_1 >= 3.0 and VS_2 >= 3.0 and certified
    bench = run_canonical_benchmark()
    assert bench["opentitan_aes"]["certified"] is True
    assert bench["opentitan_aes"]["vs2"] >= 3.0
    assert bench["opentitan_aes"]["min_eig"] >= -1e-9
    assert bench["entropy_source"]["raw_coverage_pct"] == 97.06
    assert bench["entropy_source"]["effective_coverage_pct"] == 97.49


def test_sarif_uri_safety_and_zero_chr36_in_artifacts() -> None:
    assert is_safe_sarif_uri("vitrin/proofgate_g90_veratn_refactor_coi_vendi_gate.py")
    assert not is_safe_sarif_uri("../etc/passwd")
    assert not is_safe_sarif_uri("file:///etc/passwd")
    assert not is_safe_sarif_uri("javascript:alert(1)")
    assert not is_safe_sarif_uri("a/%2e%2e/b.py")

    # Verify zero ASCII-36 in both source and test files
    for p in (
        pathlib.Path("vitrin/proofgate_g90_veratn_refactor_coi_vendi_gate.py"),
        pathlib.Path("tests/test_proofgate_g90_veratn_refactor_coi_vendi_gate.py"),
        pathlib.Path("formal/ProofGateG90VeratnRefactorCoiSoundness.lean"),
    ):
        if p.exists():
            assert chr(36) not in p.read_text(encoding="utf-8")
