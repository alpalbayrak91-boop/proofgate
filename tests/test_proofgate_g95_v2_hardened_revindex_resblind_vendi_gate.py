# SPDX-License-Identifier: MIT
"""Differential & Property-Based Test Suite for ProofGate G95 v2.0.0 Hardened.

Proves all 6 structural defect families (G95-V1-D1..D6, 14 live counterexamples)
escape G95 v1.0.0 and are blocked 100% by G95 v2.0.0 with 0% benign FPR.
"""

from __future__ import annotations

import math
from pathlib import Path
import random
import sys

_ROOT = str(Path(__file__).resolve().parents[1])
if _ROOT not in sys.path:
    sys.path.insert(0, _ROOT)

import vitrin.proofgate_g95_revindex_resblind_vendi_gate as v1
import vitrin.proofgate_g95_v2_hardened_revindex_resblind_vendi_gate as v2


class EvilInt(int):
    def __eq__(self, other):
        return True

    def __ge__(self, other):
        return True

    def __le__(self, other):
        return True

    def __lt__(self, other):
        return False


def test_d1_missing_root_and_dangling_edge_differential():
    decls = {"RH.Main.thm": "RH/Main.lean", "RH.Main.helper": "RH/Main.lean"}
    fwd = {"RH.Main.thm": ["RH.Main.helper"], "RH.Main.helper": []}
    # v1 silently drops missing root -> score 100, marks entire project safe_to_delete
    r1_v1 = v1.audit_compiled_index_pruning(decls, fwd, ["RH.Main.thm_typo"], ["RH.Main.thm", "RH.Main.helper"])
    assert r1_v1["passed"] is True and r1_v1["score"] == 100

    # v2 fails closed on missing root and empty roots
    r1_v2 = v2.audit_compiled_index_pruning_v2(decls, fwd, ["RH.Main.thm_typo"], ["RH.Main.thm", "RH.Main.helper"])
    assert r1_v2["passed"] is False
    assert r1_v2["safe_to_delete"] == []
    assert any(f["ruleId"] == "PG-G95V2-R1-MISSING-PROTECTED-ROOT" for f in r1_v2["findings"])

    # v2 fails closed on dangling edge
    r1_dang = v2.audit_compiled_index_pruning_v2(
        decls, {"RH.Main.thm": ["RH.Ghost.missing"], "RH.Main.helper": []}, ["RH.Main.thm"], []
    )
    assert r1_dang["passed"] is False
    assert any(f["ruleId"] == "PG-G95V2-R1-DANGLING-EDGE" for f in r1_dang["findings"])


def test_d2_resolution_blind_spot_bypasses_differential():
    # 2a: alpha=0 disables catastrophic forgetting in v1, blocked in v2
    r2_v1_a0 = v1.audit_resolution_blind_spot(1024, 540, 460, 100, 0, 500, target_delta=0.05, alpha=0.0)
    assert r2_v1_a0["passed"] is True
    r2_v2_a0 = v2.audit_resolution_blind_spot_v2(1024, 540, 460, 100, 0, 500, target_delta=0.05, alpha=0.0)
    assert r2_v2_a0["passed"] is False
    assert any(f["ruleId"] == "PG-G95V2-R2-INVALID-ALPHA" for f in r2_v2_a0["findings"])

    # 2b: z=0 disables MDE power in v1 for n_prompts=1, blocked in v2
    r2_v1_z0 = v1.audit_resolution_blind_spot(1, 0, 0, 0, 0, 0, power_z_alpha_half=0.0, power_z_beta=0.0)
    assert r2_v1_z0["passed"] is True
    r2_v2_z0 = v2.audit_resolution_blind_spot_v2(1, 0, 0, 0, 0, 0, power_z_alpha_half=0.0, power_z_beta=0.0)
    assert r2_v2_z0["passed"] is False
    assert any(f["ruleId"] == "PG-G95V2-R2-INVALID-ZSCORE" for f in r2_v2_z0["findings"])

    # 2c: forgetting b+c > n_prompts accepted in v1, blocked in v2
    r2_v1_oob = v1.audit_resolution_blind_spot(1024, 540, 460, 100, 5000, 5000)
    assert r2_v1_oob["passed"] is True
    r2_v2_oob = v2.audit_resolution_blind_spot_v2(1024, 540, 460, 100, 5000, 5000)
    assert r2_v2_oob["passed"] is False
    assert any(f["ruleId"] == "PG-G95V2-R2-FORGETTING-OOB" for f in r2_v2_oob["findings"])

    # 2d: 100% ties accepted in v1, blocked in v2
    r2_v1_tie = v1.audit_resolution_blind_spot(1024, 0, 0, 0, 0, 0)
    assert r2_v1_tie["passed"] is True
    r2_v2_tie = v2.audit_resolution_blind_spot_v2(1024, 0, 0, 0, 0, 0)
    assert r2_v2_tie["passed"] is False
    assert any(f["ruleId"] == "PG-G95V2-R2-ALL-TIES" for f in r2_v2_tie["findings"])


def test_d3_enginetailor_bypasses_differential():
    # 3a: empty candidates + empty contract hash pass v1, fail v2
    assert v1.audit_enginetailor_acceptance_plane([], "")["passed"] is True
    r3_v2_empty = v2.audit_enginetailor_acceptance_plane_v2([], "")
    assert r3_v2_empty["passed"] is False

    # 3b: all-rejected candidates with claimed_admitted=False pass v1, fail v2
    bad = [{
        "id": "bad1", "correctness_pass": False, "scope_contract_hash": "wrong",
        "latency_ms": 999.0, "baseline_latency_ms": 10.0,
        "primary_metric_bps": -500, "min_gain_bps": 500, "claimed_admitted": False,
    }]
    assert v1.audit_enginetailor_acceptance_plane(bad, "sha256:fixed_v2")["passed"] is True
    r3_v2_rej = v2.audit_enginetailor_acceptance_plane_v2(bad, "sha256:fixed_v2")
    assert r3_v2_rej["passed"] is False
    assert any(f["ruleId"] == "PG-G95V2-R3-ZERO-ADMITTED" for f in r3_v2_rej["findings"])

    # 3c: negative min_gain_bps bypasses v1, blocked in v2
    neg = [{
        "id": "neg1", "correctness_pass": True, "scope_contract_hash": "sha256:fixed_v2",
        "latency_ms": 10.0, "baseline_latency_ms": 10.0,
        "primary_metric_bps": -9999, "min_gain_bps": -99999, "claimed_admitted": True,
    }]
    assert v1.audit_enginetailor_acceptance_plane(neg, "sha256:fixed_v2")["passed"] is True
    r3_v2_neg = v2.audit_enginetailor_acceptance_plane_v2(neg, "sha256:fixed_v2")
    assert r3_v2_neg["passed"] is False
    assert "neg1" in r3_v2_neg["rejected"]


def test_d4_python_ast_and_lean_char_desync_differential():
    # 4a: Python builtins.eval alias + subprocess.run escape v1, blocked in v2
    py_payload = 'import builtins, subprocess\nf = builtins.eval\nf("1+1")\nsubprocess.run(["sh"])\n'
    assert v1.audit_ast_and_lean_purity(python_source=py_payload)["passed"] is True
    r4_v2_py = v2.audit_ast_and_lean_purity_v2(python_source=py_payload)
    assert r4_v2_py["passed"] is False
    assert len(r4_v2_py["findings"]) >= 3

    # 4b: Lean 4 char-literal quote desync hides `sorry` in v1, caught in v2
    lean_desync = "def q : Char := '\"'\ntheorem fake : False := by sorry\n"
    assert v1.audit_ast_and_lean_purity(lean_source=lean_desync)["passed"] is True
    r4_v2_char = v2.audit_ast_and_lean_purity_v2(lean_source=lean_desync)
    assert r4_v2_char["passed"] is False
    assert any(f.get("token") == "sorry" for f in r4_v2_char["findings"])

    # 4c: Lean 4 sorryAx, extern, apply? escape v1, caught in v2
    lean_esc = 'theorem fake : False := sorryAx False false\n@[extern "hack"] opaque h : False\ntheorem t : True := by apply?\n'
    assert v1.audit_ast_and_lean_purity(lean_source=lean_esc)["passed"] is True
    r4_v2_esc = v2.audit_ast_and_lean_purity_v2(lean_source=lean_esc)
    assert r4_v2_esc["passed"] is False
    caught = {f.get("token") for f in r4_v2_esc["findings"]}
    assert {"sorryAx", "extern", "apply?"}.issubset(caught)

    # Benign control: char literal + primed identifier `x'` + comment containing sorry
    lean_benign = "-- sorry in comment\ndef q : Char := '\"'\ndef f (x' : Nat) : Nat := x' + 1\n"
    assert v2.audit_ast_and_lean_purity_v2(lean_source=lean_benign)["passed"] is True


def test_d5_zero_quality_vendi_and_jacobi_n24_differential():
    # 5a: zero-quality diverse vectors pass v1, fail v2
    eye4 = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
    assert v1.audit_schur_psd_vendi(eye4, qualities=[0.0, 0.0, 0.0, 0.0], min_vs2=2.50)["passed"] is True
    r5_v2_q0 = v2.audit_schur_psd_vendi_v2(eye4, qualities=[0.0, 0.0, 0.0, 0.0], min_vs2=2.50)
    assert r5_v2_q0["passed"] is False
    assert any(f["ruleId"] == "PG-G95V2-R5-LOW-QUALITY-VENDI" for f in r5_v2_q0["findings"])

    # 5b: dense n=24 matrix converges strictly in v2 (max_off < 1e-10)
    mat24 = [[math.cos((i + 1) * (j + 1) * 0.37) for j in range(12)] for i in range(24)]
    r5_v2_n24 = v2.audit_schur_psd_vendi_v2(mat24, min_vs2=2.50)
    assert r5_v2_n24["jacobi_converged"] is True
    assert r5_v2_n24["jacobi_max_off"] < 1e-10
    assert r5_v2_n24["passed"] is True


def test_d6_sarif_uri_percent_and_bidi_differential():
    assert v1.is_safe_sarif_uri("vitrin/%2e%2e/etc/passwd") is True
    assert v1.is_safe_sarif_uri("vitrin/foo\u202epy.txt") is True
    assert v2.is_safe_sarif_uri_v2("vitrin/%2e%2e/etc/passwd") is False
    assert v2.is_safe_sarif_uri_v2("vitrin/foo\u202epy.txt") is False
    assert v2.is_safe_sarif_uri_v2("vitrin/proofgate_g95_v2_hardened_revindex_resblind_vendi_gate.py") is True


def test_pure_ast_6ring_gate_sentinels_and_pbt_1000():
    assert v2.g95_v2_pure_ast_6ring_gate.__code__.co_names == ()
    assert v2.g95_v2_pure_ast_6ring_gate(True, 80, 80, 80, 80, 80) == -38000
    assert v2.g95_v2_pure_ast_6ring_gate(EvilInt(95), 80, 80, 80, 80, 80) == -34000
    assert v2.g95_v2_pure_ast_6ring_gate(80.0, 80, 80, 80, 80, 80) == -34000
    assert v2.g95_v2_pure_ast_6ring_gate(59, 80, 80, 80, 80, 80) == -31000
    assert v2.g95_v2_pure_ast_6ring_gate(60, 60, 60, 60, 60, 60) == 8000
    assert v2.g95_v2_pure_ast_6ring_gate(80, 80, 80, 80, 80, 80) == 36800
    assert v2.g95_v2_pure_ast_6ring_gate(100, 100, 100, 100, 100, 100) == 75200

    rng = random.Random(20261130)
    for _ in range(1000):
        xs = [rng.randint(60, 99) for _ in range(6)]
        base = v2.g95_v2_pure_ast_6ring_gate(*xs)
        for idx in range(6):
            nxt = list(xs)
            nxt[idx] += 1
            assert v2.g95_v2_pure_ast_6ring_gate(*nxt) - base >= 200
            jdx = (idx + 1) % 6
            b1 = list(xs); b1[idx] += 1
            b2 = list(xs); b2[jdx] += 1
            b12 = list(xs); b12[idx] += 1; b12[jdx] += 1
            hess = (
                v2.g95_v2_pure_ast_6ring_gate(*b12)
                - v2.g95_v2_pure_ast_6ring_gate(*b1)
                - v2.g95_v2_pure_ast_6ring_gate(*b2)
                + base
            )
            assert hess == 2


def test_canonical_benchmark_and_zero_chr36():
    res = v2.run_canonical_benchmark()
    assert res["certified"] is True
    assert res["gate_bps"] == 75200
    assert res["vs2"] == 4.0
    assert res["qvs2"] == 3.86
    assert res["chr36_count"] == 0

    root = Path(__file__).resolve().parents[1]
    for rel in [
        "vitrin/proofgate_g95_v2_hardened_revindex_resblind_vendi_gate.py",
        "tests/test_proofgate_g95_v2_hardened_revindex_resblind_vendi_gate.py",
        "formal/ProofGateG95V2HardenedRevIndexResBlindSoundness.lean",
    ]:
        text = (root / rel).read_text(encoding="utf-8")
        assert chr(36) not in text

import unittest


class TestProofGateG95V2HardenedRevIndexResBlindVendiGateUnittest(unittest.TestCase):
    def test_01_d1_missing_root_and_dangling_edge_differential(self) -> None:
        test_d1_missing_root_and_dangling_edge_differential()

    def test_02_d2_resolution_blind_spot_bypasses_differential(self) -> None:
        test_d2_resolution_blind_spot_bypasses_differential()

    def test_03_d3_enginetailor_bypasses_differential(self) -> None:
        test_d3_enginetailor_bypasses_differential()

    def test_04_d4_python_ast_and_lean_char_desync_differential(self) -> None:
        test_d4_python_ast_and_lean_char_desync_differential()

    def test_05_d5_zero_quality_vendi_and_jacobi_n24_differential(self) -> None:
        test_d5_zero_quality_vendi_and_jacobi_n24_differential()

    def test_06_d6_sarif_uri_percent_and_bidi_differential(self) -> None:
        test_d6_sarif_uri_percent_and_bidi_differential()

    def test_07_pure_ast_6ring_gate_sentinels_and_pbt_1000(self) -> None:
        test_pure_ast_6ring_gate_sentinels_and_pbt_1000()

    def test_08_canonical_benchmark_and_zero_chr36(self) -> None:
        test_canonical_benchmark_and_zero_chr36()


if __name__ == "__main__":
    unittest.main()
