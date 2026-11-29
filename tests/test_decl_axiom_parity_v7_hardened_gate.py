"""Pytest suite for ProofGate Decl-Axiom Parity Gate v7.0.0 Hardened (D29..D34 closure)."""
from __future__ import annotations

import pathlib
import sys

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from proofgate.decl_axiom_parity_v7_hardened_gate import (  # noqa: E402
    MODULE_VERSION_DECL_AXIOM_PARITY_V7,
    ParityInputs,
    export_decl_axiom_parity_sarif_v210,
    is_parity_clean,
    live_chr36_scan,
    run_self_test,
    score_decl_axiom_parity,
    verify_proof_decl_axiom_parity_v7,
)


def test_d29_universe_polymorphic_theorem_closure() -> None:
    src = (
        "namespace D29\n"
        "theorem u_hidden.{u} (α : Type u) (x : α) : x = x := rfl\n"
        "lemma l_multi.{u, v} (α : Type u) (β : Type v) (a : α) : a = a := rfl\n"
        "theorem t_ascii : True := trivial\n"
        "end D29\n"
    )
    r_bad = verify_proof_decl_axiom_parity_v7(src, "'D29.t_ascii' does not depend on any axioms\n", 1)
    assert r_bad.passed is False
    assert r_bad.score_bps == 5
    assert r_bad.actual_theorem_count == 3
    assert "D29.u_hidden" in r_bad.declared_theorems
    assert "D29.l_multi" in r_bad.declared_theorems

    r_ok = verify_proof_decl_axiom_parity_v7(
        src,
        "'D29.u_hidden' does not depend on any axioms\n"
        "'D29.l_multi' does not depend on any axioms\n"
        "'D29.t_ascii' does not depend on any axioms\n",
        3,
    )
    assert r_ok.passed is True
    assert r_ok.score_bps == 20000


def test_d30_private_theorem_receipt_and_forged_rejection() -> None:
    src_priv = "namespace D30\nprivate theorem p_real : True := trivial\nend D30\n"
    r_ok = verify_proof_decl_axiom_parity_v7(
        src_priv, "'_private.tmp.Job.0.D30.p_real' does not depend on any axioms\n", 1
    )
    assert r_ok.passed is True
    assert r_ok.score_bps == 20000
    assert r_ok.private_theorems == ("D30.p_real",)

    # Forged _private receipt for a public theorem must fail closed
    src_pub = "namespace D30\ntheorem p_real : True := trivial\nend D30\n"
    r_forged = verify_proof_decl_axiom_parity_v7(
        src_pub, "'_private.tmp.Job.0.D30.p_real' does not depend on any axioms\n", 1
    )
    assert r_forged.passed is False
    assert r_forged.score_bps == 6
    assert "_private.tmp.Job.0.D30.p_real" in r_forged.phantom_theorems


def test_d31_init_delab_run_elab_hooks_rejected() -> None:
    cases = [
        "import Lean\nnamespace D31\ndef myInit : IO Unit := pure ()\n@[init myInit] def x : Unit := ()\ntheorem t : True := trivial\nend D31\n",
        "import Lean\nnamespace D31\nattribute [builtin_init myInit] x\ntheorem t : True := trivial\nend D31\n",
        "import Lean\nnamespace D31\nrun_elab pure ()\ntheorem t : True := trivial\nend D31\n",
        "import Lean\nnamespace D31\n@[delab app.Nat.add] def myDelab := ()\ntheorem t : True := trivial\nend D31\n",
    ]
    for src in cases:
        res = verify_proof_decl_axiom_parity_v7(src, "'D31.t' does not depend on any axioms\n", 1)
        assert res.passed is False
        assert res.score_bps == 4
        assert any(f["code"] == "PG-PARITY-SRC-ELAB-MACRO" for f in res.findings)


def test_d32_kernel_api_and_trust_axiom_refs_rejected() -> None:
    cases = [
        "import Lean\nnamespace D32\ndef k := @Lean.addDecl\ntheorem t : True := trivial\nend D32\n",
        "import Lean\nnamespace D32\ndef k := @Lean.Elab.Tactic.closeMainGoal\ntheorem t : True := trivial\nend D32\n",
        "namespace D32\ndef k := @Lean.ofReduceBool\ntheorem t : True := trivial\nend D32\n",
    ]
    for src in cases:
        res = verify_proof_decl_axiom_parity_v7(src, "'D32.t' does not depend on any axioms\n", 1)
        assert res.passed is False
        assert res.score_bps == 4
        assert any(f["code"] == "PG-PARITY-SRC-KERNEL-API" for f in res.findings)


def test_d33_syntax_and_declare_syntax_cat_rejected() -> None:
    src = (
        "namespace D33\n"
        "declare_syntax_cat my_cat\n"
        'syntax "my_tok" : my_cat\n'
        "theorem t33 : True := trivial\n"
        "end D33\n"
    )
    res = verify_proof_decl_axiom_parity_v7(src, "'D33.t33' does not depend on any axioms\n", 1)
    assert res.passed is False
    assert res.score_bps == 4
    assert any(f["code"] == "PG-PARITY-SRC-ELAB-MACRO" for f in res.findings)


def test_d34_spaced_path_receipts_and_sorry_detection() -> None:
    src = "namespace D34\ntheorem t34 : True := trivial\nend D34\n"
    r_ok = verify_proof_decl_axiom_parity_v7(
        src, "/tmp/my dir/sub folder/Job.lean:4:0: info: 'D34.t34' does not depend on any axioms\n", 1
    )
    assert r_ok.passed is True
    assert r_ok.score_bps == 20000

    r_sorry = verify_proof_decl_axiom_parity_v7(
        src, "/tmp/my dir/Job.lean:4:0: info: 'D34.t34' depends on axioms: [sorryAx]\n", 1
    )
    assert r_sorry.passed is False
    assert r_sorry.score_bps == 1

    r_warn = verify_proof_decl_axiom_parity_v7(
        src,
        "/tmp/my dir/Job.lean:4:0: warning: declaration uses 'sorry'\n"
        "/tmp/my dir/Job.lean:4:0: info: 'D34.t34' does not depend on any axioms\n",
        1,
    )
    assert r_warn.passed is False
    assert r_warn.score_bps == 1


def test_v6_regressions_preserved() -> None:
    src = "namespace D23\ntheorem α_hidden : True := trivial\ntheorem «a b» : True := trivial\nend D23\n"
    res = verify_proof_decl_axiom_parity_v7(
        src,
        "'D23.α_hidden' does not depend on any axioms\n'D23.«a b»' does not depend on any axioms\n",
        2,
    )
    assert res.passed is True
    assert res.score_bps == 20000


def test_sarif_v210_and_zero_chr36() -> None:
    src = "namespace S\ntheorem t.{u} (α : Type u) (x : α) : x = x := rfl\nend S\n"
    res = verify_proof_decl_axiom_parity_v7(src, "", 1)
    sarif = export_decl_axiom_parity_sarif_v210(res)
    assert sarif["version"] == "2.1.0"
    assert sarif["runs"][0]["tool"]["driver"]["version"] == MODULE_VERSION_DECL_AXIOM_PARITY_V7
    assert len(sarif["runs"][0]["results"]) >= 1
    assert live_chr36_scan([src]) == 0


def test_bool_and_negative_inputs_fail_closed() -> None:
    assert is_parity_clean(ParityInputs(True, 1, 1, 0, 0, 0, 0, 0)) is False  # type: ignore[arg-type]
    assert score_decl_axiom_parity(ParityInputs(-1, 1, 1, 0, 0, 0, 0, 0)) == 0


def test_self_test_10000_pbt() -> None:
    out = run_self_test()
    assert out["status"] == "PASS"
    assert out["pbt_trials"] == 10000
    assert out["min_separation_gap_bps"] >= 19993
    assert out["chr36_count"] == 0
