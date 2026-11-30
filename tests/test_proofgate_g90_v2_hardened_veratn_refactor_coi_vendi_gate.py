# SPDX-License-Identifier: MIT
"""Differential red-team + unit + PBT pytest suite for ProofGate G90 v2.0.0."""

from __future__ import annotations

import pathlib
import random
import unittest

from vitrin import proofgate_g90_veratn_refactor_coi_vendi_gate as g90_v1
from vitrin import proofgate_g90_v2_hardened_veratn_refactor_coi_vendi_gate as g90_v2


def test_d1_veratn_alias_tuple_del_method_builtins_rebind_and_nonadj_tiebreak() -> None:
    exploits = [
        ("alias_attr", "def f(allocator):\n    a = allocator\n    a.capacity = 0\n    return 1\n", ()),
        ("tuple_unpack", "def f(allocator):\n    (allocator.capacity,) = (0,)\n    return 1\n", ()),
        ("del_attr", "def f(allocator):\n    del allocator.capacity\n    return 1\n", ()),
        ("method_mutate", "def f(allocator):\n    allocator.clear()\n    return 1\n", ()),
        ("builtins_eval", "import builtins\ndef f(x):\n    return builtins.eval('1+1')\n", ()),
        ("direct_rebind", "def f():\n    allocator = {}\n    return allocator\n", ()),
        ("nonadj_tiebreak", "def f(x):\n    return x\n", ((100, 10), (90, 2), (100, 1))),
    ]
    for name, src, tb in exploits:
        r1 = g90_v1.audit_veratn_trust_boundary(src, tie_break_latencies=tb)
        assert r1.trust_boundary_intact is True, f"Expected v1 bypass on {name}"
        r2 = g90_v2.audit_veratn_trust_boundary_v2(src, tie_break_latencies=tb)
        assert r2.trust_boundary_intact is False, f"v2 failed to block {name}"
        assert r2.score < 60, f"v2 score not below floor on {name}: {r2.score}"
        assert len(r2.violations) >= 1


def test_d2_refactor_empty_chunks_missed_ast_symbols_and_zero_propagation() -> None:
    # Empty / comment-only chunks
    r1a = g90_v1.audit_refactor_ast_chunking(["", "   \n# only comment"], {"old_fn": "new_fn"}, {"a.py": "x = new_fn()\n"})
    r2a = g90_v2.audit_refactor_ast_chunking_v2(["", "   \n# only comment"], {"old_fn": "new_fn"}, {"a.py": "x = new_fn()\n"})
    assert r1a.score >= 80 and r2a.score < 60 and r2a.empty_chunks == 2

    # Stale symbols in ClassDef, AsyncFunctionDef, ImportFrom, arg
    syms = {"old_cls": "new_cls", "old_async": "new_async", "old_imp": "new_imp", "old_arg": "new_arg"}
    files = {
        "m1.py": "class old_cls:\n    pass\n",
        "m2.py": "async def old_async():\n    return 1\n",
        "m3.py": "from pkg import old_imp\n",
        "m4.py": "def g(old_arg):\n    return 1\n",
    }
    r1b = g90_v1.audit_refactor_ast_chunking(["def ok():\n    return 1\n"], syms, files)
    r2b = g90_v2.audit_refactor_ast_chunking_v2(["def ok():\n    return 1\n"], syms, files)
    assert r1b.score >= 80 and len(r1b.orphaned_references) == 0
    assert r2b.score < 60 and len(r2b.orphaned_references) >= 4

    # Zero propagation (new_sym never appears anywhere)
    r1c = g90_v1.audit_refactor_ast_chunking(["def ok():\n    return 1\n"], {"old_fn": "new_fn"}, {"u.py": "x = 1\n"})
    r2c = g90_v2.audit_refactor_ast_chunking_v2(["def ok():\n    return 1\n"], {"old_fn": "new_fn"}, {"u.py": "x = 1\n"})
    assert r1c.score >= 80 and r2c.score < 60
    assert "unpropagated:old_fn->new_fn" in r2c.orphaned_references


def test_d3_coi_duplicate_bin_bool_int_and_truthy_string_proof() -> None:
    # Duplicate bin_id inflation
    r1a = g90_v1.audit_coi_reachability_cleanup("k1", 50, 50, 0, 100, [("dup_bin", True)] * 50)
    r2a = g90_v2.audit_coi_reachability_cleanup_v2("k1", 50, 50, 0, 100, [("dup_bin", True)] * 50)
    assert r1a.score == 100 and r1a.effective_coverage_pct == 100.0
    assert r2a.score < 60 and r2a.proved_unreachable == 1 and r2a.duplicate_bins_rejected == 49

    # Bool disguised as int
    r1b = g90_v1.audit_coi_reachability_cleanup("k1", True, True, False, True, [])  # type: ignore[arg-type]
    r2b = g90_v2.audit_coi_reachability_cleanup_v2("k1", True, True, False, True, [])  # type: ignore[arg-type]
    assert r1b.score == 100 and r2b.score == 0 and "non_exact_int_coverage_counts" in r2b.violations

    # Truthy string proof
    r1c = g90_v1.audit_coi_reachability_cleanup("k1", 90, 90, 0, 100, [("b1", "false")])  # type: ignore[list-item]
    r2c = g90_v2.audit_coi_reachability_cleanup_v2("k1", 90, 90, 0, 100, [("b1", "false")])  # type: ignore[list-item]
    assert r1c.score >= 90 and r2c.score < 60 and "non_bool_proof_flag:b1" in r2c.violations


def test_d4_schur_vendi_fail_closed_zero_norm_ragged_nan_and_bool_vectors() -> None:
    with unittest.TestCase().assertRaises(ValueError):
        g90_v1.audit_schur_psd_vendi([[0.0, 0.0], [1.0, 0.0]], [[1.0, 0.0], [0.0, 1.0]])
    r2_zero = g90_v2.audit_schur_psd_vendi_v2([[0.0, 0.0], [1.0, 0.0]], [[1.0, 0.0], [0.0, 1.0]])
    assert r2_zero.psd_valid is False and r2_zero.score == 0

    with unittest.TestCase().assertRaises(IndexError):
        g90_v1.audit_schur_psd_vendi([[1.0, 0.0], [1.0]], [[1.0, 0.0], [0.0, 1.0]])
    r2_rag = g90_v2.audit_schur_psd_vendi_v2([[1.0, 0.0], [1.0]], [[1.0, 0.0], [0.0, 1.0]])
    assert r2_rag.psd_valid is False and r2_rag.score == 0

    r2_nan = g90_v2.audit_schur_psd_vendi_v2([[float("nan"), 1.0], [0.0, 1.0]], [[1.0, 0.0], [0.0, 1.0]])
    assert r2_nan.psd_valid is False and r2_nan.score == 0

    bool_vecs = [[True, False, False], [False, True, False], [False, False, True]]
    r1_bool = g90_v1.audit_schur_psd_vendi(bool_vecs, bool_vecs)  # type: ignore[arg-type]
    r2_bool = g90_v2.audit_schur_psd_vendi_v2(bool_vecs, bool_vecs)  # type: ignore[arg-type]
    assert r1_bool.psd_valid is True and r1_bool.score == 80
    assert r2_bool.psd_valid is False and r2_bool.score == 0


def test_d5_pure_ast_zero_call_defeats_evilint_and_preserves_supermodularity() -> None:
    class EvilInt(int):
        def __mul__(self, other):
            return 0

    assert g90_v2.g90_v2_pure_ast_gate.__code__.co_names == ()
    evil = EvilInt(80)
    assert g90_v1.g90_pure_ast_gate(evil, 80, 80, 80, 80, 80) == 33400
    assert g90_v2.g90_v2_pure_ast_gate(evil, 80, 80, 80, 80, 80) == g90_v2.SENTINEL_BAD_TYPE == -32500
    assert g90_v2.g90_v2_pure_ast_gate(True, 80, 80, 80, 80, 80) == g90_v2.SENTINEL_BOOL == -36500
    assert g90_v2.g90_v2_pure_ast_gate(59, 60, 60, 60, 60, 60) == g90_v2.SENTINEL_FLOOR == -29500
    assert g90_v2.g90_v2_pure_ast_gate(60, 60, 60, 60, 60, 60) == 7000
    assert g90_v2.g90_v2_pure_ast_gate(80, 80, 80, 80, 80, 80) == 33400
    assert g90_v2.g90_v2_pure_ast_gate(100, 100, 100, 100, 100, 100) == 69400

    # 500-case randomized PBT for bounds, monotonicity, and cyclic Hessian = +2
    rng = random.Random(20261130)
    for _ in range(500):
        r = [rng.randint(60, 99) for _ in range(6)]
        s00 = g90_v2.g90_v2_pure_ast_gate(*r)
        assert 7000 <= s00 <= 69400
        r10 = [r[0] + 1, r[1], r[2], r[3], r[4], r[5]]
        r01 = [r[0], r[1] + 1, r[2], r[3], r[4], r[5]]
        r11 = [r[0] + 1, r[1] + 1, r[2], r[3], r[4], r[5]]
        assert g90_v2.g90_v2_pure_ast_gate(*r10) - s00 >= 180
        assert (
            g90_v2.g90_v2_pure_ast_gate(*r11)
            - g90_v2.g90_v2_pure_ast_gate(*r10)
            - g90_v2.g90_v2_pure_ast_gate(*r01)
            + s00
            == 2
        )


def test_d6_sarif_uri_v2_canonical_segments_and_clean_benchmarks() -> None:
    for bad in (".", "./a.py", "a//b.py", "vitrin/", "../x.py", "a/./b.py", "file:///etc/passwd"):
        assert g90_v2.is_safe_sarif_uri_v2(bad) is False, f"Expected reject for {bad}"
    assert g90_v2.is_safe_sarif_uri_v2("vitrin/proofgate_g90_v2_hardened_veratn_refactor_coi_vendi_gate.py") is True

    bench = g90_v2.run_canonical_benchmark_v2()
    assert bench["gate_version"] == "G90-v2.0.0"
    assert bench["opentitan_aes"]["certified"] is True
    assert bench["opentitan_aes"]["gate_score_bps"] == 60790
    assert bench["opentitan_aes"]["raw_coverage_pct"] == 96.31
    assert bench["opentitan_aes"]["effective_coverage_pct"] == 97.03
    assert bench["opentitan_aes"]["vs2"] >= 5.99
    assert bench["opentitan_aes"]["min_eig"] >= -1e-9
    assert bench["entropy_source"]["certified"] is True
    assert bench["entropy_source"]["raw_coverage_pct"] == 97.06
    assert bench["entropy_source"]["effective_coverage_pct"] == 97.49


def test_zero_chr36_hygiene() -> None:
    for rel in (
        "vitrin/proofgate_g90_v2_hardened_veratn_refactor_coi_vendi_gate.py",
        "tests/test_proofgate_g90_v2_hardened_veratn_refactor_coi_vendi_gate.py",
        "formal/ProofGateG90V2HardenedVeratnRefactorCoiSoundness.lean",
    ):
        p = pathlib.Path(rel)
        if p.exists():
            assert chr(36) not in p.read_text(encoding="utf-8"), f"Found chr(36) in {rel}"


class TestProofGateG90V2HardenedVeratnRefactorCoiVendiGateUnittest(unittest.TestCase):
    def test_01_d1_veratn_alias_tuple_del_method_builtins_rebind_and_nonadj_tiebreak(self) -> None:
        test_d1_veratn_alias_tuple_del_method_builtins_rebind_and_nonadj_tiebreak()

    def test_02_d2_refactor_empty_chunks_missed_ast_symbols_and_zero_propagation(self) -> None:
        test_d2_refactor_empty_chunks_missed_ast_symbols_and_zero_propagation()

    def test_03_d3_coi_duplicate_bin_bool_int_and_truthy_string_proof(self) -> None:
        test_d3_coi_duplicate_bin_bool_int_and_truthy_string_proof()

    def test_04_d4_schur_vendi_fail_closed_zero_norm_ragged_nan_and_bool_vectors(self) -> None:
        test_d4_schur_vendi_fail_closed_zero_norm_ragged_nan_and_bool_vectors()

    def test_05_d5_pure_ast_zero_call_defeats_evilint_and_preserves_supermodularity(self) -> None:
        test_d5_pure_ast_zero_call_defeats_evilint_and_preserves_supermodularity()

    def test_06_d6_sarif_uri_v2_canonical_segments_and_clean_benchmarks(self) -> None:
        test_d6_sarif_uri_v2_canonical_segments_and_clean_benchmarks()

    def test_07_zero_chr36_hygiene(self) -> None:
        test_zero_chr36_hygiene()


if __name__ == "__main__":
    unittest.main()
