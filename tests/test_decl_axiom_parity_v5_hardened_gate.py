"""Pytest suite for ProofGate DeclAxiomParityGate v5.0.0 Hardened (D1..D22 + 10k PBT)."""

from __future__ import annotations

import json
import random

import pytest

from proofgate.decl_axiom_parity_v5_hardened_gate import (
    MODULE_VERSION_DECL_AXIOM_PARITY_V5,
    ParityInputs,
    export_decl_axiom_parity_sarif_v210,
    is_parity_clean,
    live_chr36_scan,
    run_self_test,
    score_decl_axiom_parity,
    verify_proof_decl_axiom_parity_v5,
)


def test_self_test_passes_and_zero_chr36() -> None:
    rep = run_self_test()
    assert rep["status"] == "PASS"
    assert rep["module_version"] == MODULE_VERSION_DECL_AXIOM_PARITY_V5
    assert rep["d17_to_d22_closed"] is True
    assert rep["pbt_trials"] == 10000
    assert rep["min_separation_gap_bps"] >= 19993
    assert rep["chr36_count"] == 0
    assert live_chr36_scan() == 0


def test_clean_module_with_guillemet_prime_sameline_decide_kernel() -> None:
    src = (
        "set_option autoImplicit false\n"
        "namespace CleanV5 theorem t1' : True := trivial end CleanV5\n"
        "namespace CleanV5\n"
        "lemma «ok_guil» (n : Nat) : n = n := rfl\n"
        "theorem t_kernel (b : Bool) : (b || !b) = true := by decide +kernel\n"
        "end CleanV5\n"
    )
    out = (
        "'CleanV5.t1'' does not depend on any axioms\n"
        "'CleanV5.ok_guil' does not depend on any axioms\n"
        "'CleanV5.t_kernel' does not depend on any axioms\n"
    )
    res = verify_proof_decl_axiom_parity_v5(src, out, expected_theorem_count=3)
    assert res.passed is True
    assert res.verdict == "ACCEPT"
    assert res.score_bps == 20000
    assert res.declared_theorems == ("CleanV5.t1'", "CleanV5.ok_guil", "CleanV5.t_kernel")


@pytest.mark.parametrize(
    "case_name,src,stdout,expected_count,expected_score,expected_code",
    [
        (
            "D17a_guillemet_quote_axiom",
            'namespace D17\ndef «a"b» : Nat := 0\naxiom evil : False\ndef «c"d» : Nat := 0\ntheorem t1 : True := trivial\nend D17\n',
            "'D17.t1' does not depend on any axioms\n",
            1,
            4,
            "PG-PARITY-SRC-CUSTOM-AXIOM",
        ),
        (
            "D17b_guillemet_comment_axiom",
            "namespace D17b\ndef «a/-b» : Nat := 0\naxiom evil2 : False\ndef «c-/d» : Nat := 0\ntheorem t1 : True := trivial\nend D17b\n",
            "'D17b.t1' does not depend on any axioms\n",
            1,
            4,
            "PG-PARITY-SRC-CUSTOM-AXIOM",
        ),
        (
            "D17c_unterminated_guillemet",
            "namespace D17c\ndef «unclosed : Nat := 0\ntheorem t1 : True := trivial\nend D17c\n",
            "'D17c.t1' does not depend on any axioms\n",
            1,
            4,
            "PG-PARITY-UNTERMINATED-LEXER",
        ),
        (
            "D18_guillemet_theorem_dropped",
            "namespace D18\ntheorem «hidden» : True := trivial\ntheorem t1 : True := trivial\nend D18\n",
            "'D18.t1' does not depend on any axioms\n",
            1,
            5,
            "PG-PARITY-COUNT-MISMATCH",
        ),
        (
            "D19a_prime_theorem_forged_truncated_receipt",
            "namespace D19\ntheorem t1' : True := trivial\nend D19\n",
            "'D19.t1' does not depend on any axioms\n",
            1,
            6,
            "PG-PARITY-MISSING-PRINT-AXIOMS",
        ),
        (
            "D20_sameline_end_forged_namespaced_receipt",
            "namespace D20\ndef x : Nat := 0 end D20\ntheorem t20 : True := trivial\n",
            "'D20.t20' does not depend on any axioms\n",
            1,
            6,
            "PG-PARITY-MISSING-PRINT-AXIOMS",
        ),
        (
            "D21_decide_revert_native",
            "namespace D21\ntheorem t21 (b : Bool) : (b || !b) = true := by decide +revert +native\nend D21\n",
            "'D21.t21' does not depend on any axioms\n",
            1,
            4,
            "PG-PARITY-SRC-DECIDE-NATIVE",
        ),
        (
            "D22a_csimp_attr",
            "namespace D22\ndef s (n : Nat) : Nat := n\ndef f (n : Nat) : Nat := n\n@[csimp] theorem eq_sf : @s = @f := rfl\nend D22\n",
            "'D22.eq_sf' does not depend on any axioms\n",
            1,
            4,
            "PG-PARITY-SRC-UNSAFE-EXTERN",
        ),
        (
            "D22b_command_elab_attr",
            "namespace D22\n@[command_elab foo] def myElab := 0\ntheorem t1 : True := trivial\nend D22\n",
            "'D22.t1' does not depend on any axioms\n",
            1,
            4,
            "PG-PARITY-SRC-ELAB-MACRO",
        ),
        (
            "D22c_import_all",
            "import all Mathlib.Internal.Private\ntheorem t1 : True := trivial\n",
            "'t1' does not depend on any axioms\n",
            1,
            4,
            "PG-PARITY-SRC-IMPORT-ALL",
        ),
    ],
)
def test_d17_to_d22_adversarial_closure(
    case_name: str,
    src: str,
    stdout: str,
    expected_count: int,
    expected_score: int,
    expected_code: str,
) -> None:
    res = verify_proof_decl_axiom_parity_v5(src, stdout, expected_theorem_count=expected_count)
    assert res.passed is False, f"{case_name} unexpectedly passed"
    assert res.verdict == "REJECT"
    assert res.score_bps == expected_score
    assert any(f["code"].startswith(expected_code) for f in res.findings), res.findings


def test_d19b_and_d20_genuine_lean_receipts_zero_fp() -> None:
    r19 = verify_proof_decl_axiom_parity_v5(
        "namespace D19\ntheorem t1' : True := trivial\nend D19\n",
        "'D19.t1'' does not depend on any axioms\n",
        expected_theorem_count=1,
    )
    assert r19.passed is True and r19.score_bps == 20000

    r20 = verify_proof_decl_axiom_parity_v5(
        "namespace D20\ndef x : Nat := 0 end D20\ntheorem t20 : True := trivial\n",
        "'t20' does not depend on any axioms\n",
        expected_theorem_count=1,
    )
    assert r20.passed is True and r20.score_bps == 20000


def test_legacy_d1_to_d16_regressions_preserved() -> None:
    assert verify_proof_decl_axiom_parity_v5(
        "namespace D\ndef c1 := '\"'\naxiom evil : False\ndef c2 := '\"'\ntheorem t1 : True := trivial\nend D\n",
        "'D.t1' does not depend on any axioms\n",
        1,
    ).score_bps == 4
    assert verify_proof_decl_axiom_parity_v5(
        "theorem t1 : True := trivial\n",
        "Formal.lean:1:0: warning: declaration uses 'sorry'\n't1' does not depend on any axioms\n",
        1,
    ).score_bps == 1
    assert verify_proof_decl_axiom_parity_v5(
        "theorem t1 : True := trivial\n",
        "\"'t1' does not depend on any axioms\" : String\n",
        1,
    ).score_bps == 6


def test_fail_closed_bool_and_nonpositive_inputs() -> None:
    assert verify_proof_decl_axiom_parity_v5("theorem t : True := trivial\n", "'t' does not depend on any axioms\n", True).passed is False  # type: ignore[arg-type]
    assert verify_proof_decl_axiom_parity_v5("theorem t : True := trivial\n", "'t' does not depend on any axioms\n", 0).passed is False
    assert is_parity_clean(ParityInputs(True, 1, 1, 0, 0, 0, 0, 0)) is False  # type: ignore[arg-type]
    assert score_decl_axiom_parity(ParityInputs(1, 1, 1, 0, False, 0, 0, 0)) == 0  # type: ignore[arg-type]


def test_sarif_v210_export_zero_chr36() -> None:
    res = verify_proof_decl_axiom_parity_v5(
        "import all Foo.Bar\ntheorem t1 : True := trivial\n",
        "'t1' does not depend on any axioms\n",
        1,
    )
    sarif = export_decl_axiom_parity_sarif_v210(res)
    payload = json.dumps(sarif, sort_keys=True)
    assert sarif["version"] == "2.1.0"
    assert sarif["runs"][0]["properties"]["verdict"] == "REJECT"
    assert payload.encode("utf-8").count(36) == 0


def test_pbt_10000_noncompensatory_separation_gap() -> None:
    rng = random.Random(2026112805)
    for _ in range(10000):
        p_bad = ParityInputs(
            rng.randint(0, 15),
            rng.randint(0, 15),
            rng.randint(0, 15),
            rng.randint(0, 2),
            rng.randint(0, 2),
            rng.randint(0, 2),
            rng.randint(0, 2),
            rng.randint(0, 2),
        )
        if is_parity_clean(p_bad):
            p_bad = ParityInputs(p_bad.expected_count, p_bad.actual_count + 1, p_bad.matched_receipts, 0, 0, 0, 0, 0)
        k = rng.randint(1, 15)
        p_clean = ParityInputs(k, k, k, 0, 0, 0, 0, 0)
        assert is_parity_clean(p_clean) is True
        assert score_decl_axiom_parity(p_clean) == 20000
        assert score_decl_axiom_parity(p_bad) <= 7
        assert score_decl_axiom_parity(p_clean) - score_decl_axiom_parity(p_bad) >= 19993
