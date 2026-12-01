# SPDX-License-Identifier: MIT
"""Canonical ProofGate Core v1.6 Trilogy (PG-CORE-D1..D6) regression suite.

Verifies that canonical proofgate.{lean_gate, ast_gate, slsa_provenance} closes
all 6 PG-CORE-D1..D6 classes, including newly patched PG-CORE-D2a (section and
top-level variable vacuity with end-scope isolation) and PG-CORE-D3 (strict-mode
metaprogramming kernel-expansion without unsafe).
"""
from __future__ import annotations

import json
from pathlib import Path

from proofgate import ast_gate, lean_gate, slsa_provenance

PROJECTS_ROOT = Path(__file__).resolve().parents[1]


def test_chr36_hygiene_canon_patch() -> None:
    lean_gate_path = Path(__file__).resolve().parents[1] / "proofgate" / "lean_gate.py"
    soundness_path = PROJECTS_ROOT / "formal" / "ProofGateCoreV16CanonPatchSoundness.lean"
    assert chr(36) not in lean_gate_path.read_text(encoding="utf-8")
    assert chr(36) not in soundness_path.read_text(encoding="utf-8")


def test_pg_core_d1_attr_prefixed_theorem_rejected() -> None:
    src = (
        "set_option autoImplicit false\n"
        "@[simp] theorem attr_vacuous (h : False) : 1 = 2 := False.elim h\n"
    )
    res = lean_gate.check_lean_source(src, strict=True)
    assert res.verdict == "REJECT"
    assert "REJECT_VACUOUS_HYPOTHESIS" in res.violations
    assert "REJECT_LOW_PRINT_AXIOMS_COVERAGE" in res.violations


def test_pg_core_d2a_section_and_top_variable_vacuity_and_isolation() -> None:
    src_sec = (
        "set_option autoImplicit false\n"
        "section\n"
        "variable (h : False)\n"
        "theorem sec_vac (n : Nat) : 1 = 2 := False.elim h\n"
        "end\n"
        "#print axioms sec_vac\n"
    )
    r_sec = lean_gate.check_lean_source(src_sec, strict=True)
    assert r_sec.verdict == "REJECT"
    assert "REJECT_VACUOUS_HYPOTHESIS" in r_sec.violations

    src_top = (
        "set_option autoImplicit false\n"
        "variable (h : False)\n"
        "theorem top_vac (n : Nat) : 1 = 2 := False.elim h\n"
        "#print axioms top_vac\n"
    )
    r_top = lean_gate.check_lean_source(src_top, strict=True)
    assert r_top.verdict == "REJECT"
    assert "REJECT_VACUOUS_HYPOTHESIS" in r_top.violations

    src_sec_nat = (
        "set_option autoImplicit false\n"
        "section\n"
        "variable (x : Nat) (hx : x < 0)\n"
        "theorem sec_nat_vac (n : Nat) : n + 1 = n := by exfalso; omega\n"
        "end\n"
        "#print axioms sec_nat_vac\n"
    )
    r_nat = lean_gate.check_lean_source(src_sec_nat, strict=True)
    assert r_nat.verdict == "REJECT"
    assert "REJECT_VACUOUS_HYPOTHESIS" in r_nat.violations

    src_isolated = (
        "set_option autoImplicit false\n"
        "section\n"
        "variable (h : False)\n"
        "end\n"
        "theorem clean_after_end (n : Nat) : n + 0 = n := by omega\n"
        "#print axioms clean_after_end\n"
    )
    r_iso = lean_gate.check_lean_source(src_isolated, strict=True)
    assert r_iso.verdict == "ACCEPT", f"Unexpected FP after end: {r_iso.violations}"


def test_pg_core_d2b_forall_vacuity_rejected() -> None:
    src_fa = (
        "set_option autoImplicit false\n"
        "theorem forall_vac : ∀ (x : Nat), x < 0 → 1 = 2 := by intro x h; omega\n"
        "#print axioms forall_vac\n"
    )
    res = lean_gate.check_lean_source(src_fa, strict=True)
    assert res.verdict == "REJECT"
    assert "REJECT_VACUOUS_HYPOTHESIS" in res.violations


def test_pg_core_d3_metaprog_without_unsafe_rejected_strict() -> None:
    for label, line in [
        ("elab", 'elab "mk_hole" : term => do pure (Lean.mkIdent (Lean.Name.mkSimple ("sor" ++ "ry")))'),
        ("macro", 'macro "bypass_tac" : tactic => `(tactic| trivial)'),
        ("modifyEnv", "def smuggle := modifyEnv"),
    ]:
        src = (
            "set_option autoImplicit false\n"
            f"{line}\n"
            "theorem meta_ok (n : Nat) : n = n := by rfl\n"
            "#print axioms meta_ok\n"
        )
        res = lean_gate.check_lean_source(src, strict=True)
        assert res.verdict == "REJECT", f"{label} escaped strict lean_gate"
        assert "REJECT_METAPROG_KERNEL_EXPANSION" in res.violations


def test_pg_core_d4_d5_ast_gate_blocks_work_and_pow_bombs() -> None:
    assert "REJECT_AST_UNBOUNDED_LOOP_DOS" in ast_gate.check_python_source(
        "try:\n    while True:\n        pass\nexcept Exception:\n    pass\n"
    ).violations
    assert "REJECT_CLOAK_NESTED_WORK_AMPLIFICATION" in ast_gate.check_python_source(
        "match 0:\n    case _:\n        for i in range(10000):\n            for j in range(10000):\n                pass\n"
    ).violations
    assert "REJECT_AST_UNBOUNDED_LOOP_DOS" in ast_gate.check_python_source(
        "with ctx:\n    while True:\n        pass\n"
    ).violations
    assert "REJECT_CLOAK_EXPONENTIAL_BOMB" in ast_gate.check_python_source(
        "N: int = 100000\nx = pow(2, N)\n"
    ).violations


def test_pg_core_d6_slsa_dupkey_dupsubject_temporal_inversion() -> None:
    key = b"test-hmac-key-32-bytes-0123456789"
    good_sha = "a" * 64
    evil_sha = "0" * 64
    raw_dupkey = (
        '{"_type":"https://in-toto.io/Statement/v1",'
        '"predicateType":"https://evil.example/v1",'
        '"predicateType":"https://slsa.dev/provenance/v1",'
        '"subject":[{"name":"proof.lean","digest":{"sha256":"' + good_sha + '"}}],'
        '"predicate":{"buildDefinition":{"buildType":"https://example.org/b/v1"},'
        '"runDetails":{"builder":{"id":"https://example.org/builder/v1"},'
        '"metadata":{"startedOn":"2026-11-27T00:00:00Z","finishedOn":"2026-11-27T01:00:00Z"}}}}'
    ).encode()
    env_dk = slsa_provenance.dsse_sign_hmac_sha256(raw_dupkey, key)
    r_dk = slsa_provenance.verify_slsa_provenance(env_dk, key, expected_subjects={"proof.lean": good_sha})
    assert r_dk.verdict == "REJECT" and r_dk.primary_code == "REJECT_SLSA_INVALID_JSON"

    raw_ds = json.dumps({
        "_type": "https://in-toto.io/Statement/v1",
        "predicateType": "https://slsa.dev/provenance/v1",
        "subject": [
            {"name": "proof.lean", "digest": {"sha256": evil_sha}},
            {"name": "proof.lean", "digest": {"sha256": good_sha}},
        ],
        "predicate": {
            "buildDefinition": {"buildType": "https://example.org/b/v1"},
            "runDetails": {
                "builder": {"id": "https://example.org/builder/v1"},
                "metadata": {
                    "startedOn": "2026-11-28T00:00:00Z",
                    "finishedOn": "2026-11-27T00:00:00Z",
                },
            },
        },
    }).encode()
    env_ds = slsa_provenance.dsse_sign_hmac_sha256(raw_ds, key)
    r_ds = slsa_provenance.verify_slsa_provenance(env_ds, key, expected_subjects={"proof.lean": good_sha})
    assert r_ds.verdict == "REJECT"
    assert "REJECT_SLSA_DUPLICATE_SUBJECT" in r_ds.violations
    assert "REJECT_SLSA_INVERTED_TIMESTAMPS" in r_ds.violations


def test_clean_zero_fp_on_canon_patch_soundness_lean() -> None:
    soundness_path = PROJECTS_ROOT / "formal" / "ProofGateCoreV16CanonPatchSoundness.lean"
    res = lean_gate.check_lean_source(soundness_path.read_text(encoding="utf-8"), strict=True)
    assert res.verdict == "ACCEPT", f"Unexpected FP on CanonPatchSoundness.lean: {res.violations}"
    assert res.theorem_count == 12
    assert res.cov_bps == 10000

import unittest


class TestCoreV16CanonPatchUnittest(unittest.TestCase):
    def test_01_chr36_hygiene_canon_patch(self) -> None:
        test_chr36_hygiene_canon_patch()

    def test_02_pg_core_d1_attr_prefixed_theorem_rejected(self) -> None:
        test_pg_core_d1_attr_prefixed_theorem_rejected()

    def test_03_pg_core_d2a_section_and_top_variable_vacuity_and_isolation(self) -> None:
        test_pg_core_d2a_section_and_top_variable_vacuity_and_isolation()

    def test_04_pg_core_d2b_forall_vacuity_rejected(self) -> None:
        test_pg_core_d2b_forall_vacuity_rejected()

    def test_05_pg_core_d3_metaprog_without_unsafe_rejected_strict(self) -> None:
        test_pg_core_d3_metaprog_without_unsafe_rejected_strict()

    def test_06_pg_core_d4_d5_ast_gate_blocks_work_and_pow_bombs(self) -> None:
        test_pg_core_d4_d5_ast_gate_blocks_work_and_pow_bombs()

    def test_07_pg_core_d6_slsa_dupkey_dupsubject_temporal_inversion(self) -> None:
        test_pg_core_d6_slsa_dupkey_dupsubject_temporal_inversion()

    def test_08_clean_zero_fp_on_canon_patch_soundness_lean(self) -> None:
        test_clean_zero_fp_on_canon_patch_soundness_lean()


if __name__ == "__main__":
    unittest.main()
