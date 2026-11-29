"""Regression and adversarial closure tests for ProofGate DeclAxiomParity v8.0.0 (D35..D40)."""

from __future__ import annotations

import json
try:
    from proofgate.decl_axiom_parity_v7_hardened_gate import verify_proof_decl_axiom_parity_v7
except ImportError:
    verify_proof_decl_axiom_parity_v7 = None
from proofgate.decl_axiom_parity_v8_hardened_gate import (
    MODULE_VERSION_DECL_AXIOM_PARITY_V8,
    ParityInputsV8,
    export_decl_axiom_parity_v8_sarif_v210,
    is_parity_clean_v8,
    live_chr36_scan,
    run_self_test,
    score_decl_axiom_parity_v8,
    verify_proof_decl_axiom_parity_v8,
)


def test_d35_raw0_string_desync_bypass_on_v7_closed_on_v8():
    src = 'namespace D35\ndef s : String := r"\\"\ntheorem hidden_sorry : False := sorry\n-- "\ntheorem t_ok : True := trivial\nend D35\n'
    out = "'D35.t_ok' does not depend on any axioms\n"
    if verify_proof_decl_axiom_parity_v7 is not None:
        r_v7 = verify_proof_decl_axiom_parity_v7(src, out, 1)
        assert r_v7.passed is True and r_v7.score_bps == 20000
    r_v8 = verify_proof_decl_axiom_parity_v8(src, out, 1)
    assert r_v8.passed is False and r_v8.score_bps == 4
    assert r_v8.actual_theorem_count == 2
    assert "D35.hidden_sorry" in r_v8.declared_theorems
    assert any(f["code"] == "PG-PARITY-SRC-SORRY" for f in r_v8.findings)


def test_d36_open_in_syntax_bypass_on_v7_closed_on_v8():
    src = 'namespace D36\nopen Lean in syntax "my_tok_d36" : term\ntheorem t36 : True := trivial\nend D36\n'
    out = "'D36.t36' does not depend on any axioms\n"
    if verify_proof_decl_axiom_parity_v7 is not None:
        assert verify_proof_decl_axiom_parity_v7(src, out, 1).passed is True
    r_v8 = verify_proof_decl_axiom_parity_v8(src, out, 1)
    assert r_v8.passed is False and r_v8.score_bps == 4
    assert any(f["code"] == "PG-PARITY-SRC-ELAB-MACRO" for f in r_v8.findings)


def test_d37_bare_kernel_api_after_open_lean_closed_on_v8():
    src = 'import Lean\nnamespace D37\nopen Lean (addDecl)\ndef k := @addDecl\ntheorem t37 : True := trivial\nend D37\n'
    out = "'D37.t37' does not depend on any axioms\n"
    if verify_proof_decl_axiom_parity_v7 is not None:
        assert verify_proof_decl_axiom_parity_v7(src, out, 1).passed is True
    r_v8 = verify_proof_decl_axiom_parity_v8(src, out, 1)
    assert r_v8.passed is False and r_v8.score_bps == 4
    assert any(f["code"] == "PG-PARITY-SRC-KERNEL-API" for f in r_v8.findings)


def test_d38_guard_and_dbg_trace_closed_on_v8():
    src = 'namespace D38\n#guard 1 + 1 == 2\ndef f : Nat := dbg_trace "spoof"; 0\ntheorem t38 : True := trivial\nend D38\n'
    out = "'D38.t38' does not depend on any axioms\n"
    if verify_proof_decl_axiom_parity_v7 is not None:
        assert verify_proof_decl_axiom_parity_v7(src, out, 1).passed is True
    r_v8 = verify_proof_decl_axiom_parity_v8(src, out, 1)
    assert r_v8.passed is False and r_v8.score_bps == 4
    codes = {f["code"] for f in r_v8.findings}
    assert "PG-PARITY-SRC-EVAL-SPOOF" in codes
    assert "PG-PARITY-SRC-DBG-TRACE" in codes


def test_d39_multicolon_windows_and_uri_paths_closed_on_v8():
    src = "namespace D39\ntheorem t39 : True := trivial\nend D39\n"
    out_ok = "C:\\work\\Job.lean:4:0: info: 'D39.t39' does not depend on any axioms\n"
    out_uri = "file:///tmp/my dir/Job.lean:4:0: info: 'D39.t39' does not depend on any axioms\n"
    out_sorry = "C:\\work\\Job.lean:4:0: info: 'D39.t39' depends on axioms: [sorryAx]\n"
    if verify_proof_decl_axiom_parity_v7 is not None:
        assert verify_proof_decl_axiom_parity_v7(src, out_ok, 1).passed is False
    assert verify_proof_decl_axiom_parity_v8(src, out_ok, 1).score_bps == 20000
    assert verify_proof_decl_axiom_parity_v8(src, out_uri, 1).score_bps == 20000
    r_sorry = verify_proof_decl_axiom_parity_v8(src, out_sorry, 1)
    assert r_sorry.passed is False and r_sorry.score_bps == 1


def test_d40_phantom_sorry_and_trust_ax_closed_on_v8():
    src = "namespace D40\ntheorem t40 : True := trivial\nend D40\n"
    out_sorry = "'D40.t40' does not depend on any axioms\n'D40.helper_def' depends on axioms: [sorryAx]\n"
    out_trust = "'D40.t40' does not depend on any axioms\n'D40.helper_def' depends on axioms: [Lean.ofReduceBool]\n"
    if verify_proof_decl_axiom_parity_v7 is not None:
        assert verify_proof_decl_axiom_parity_v7(src, out_sorry, 1, strict_phantom_receipts=False).passed is True
    r_len = verify_proof_decl_axiom_parity_v8(src, out_sorry, 1, strict_phantom_receipts=False)
    r_str = verify_proof_decl_axiom_parity_v8(src, out_sorry, 1, strict_phantom_receipts=True)
    assert r_len.passed is False and r_len.score_bps == 1
    assert r_str.passed is False and r_str.score_bps == 1
    r_trust = verify_proof_decl_axiom_parity_v8(src, out_trust, 1, strict_phantom_receipts=False)
    assert r_trust.passed is False and r_trust.score_bps == 2


def test_v7_regressions_d29_d30_preserved():
    src = "namespace Reg\nprivate theorem p.{u} (a : Type u) (x : a) : x = x := rfl\nend Reg\n"
    out = "'_private.tmp.Job.0.Reg.p' does not depend on any axioms\n"
    r = verify_proof_decl_axiom_parity_v8(src, out, 1)
    assert r.passed is True and r.score_bps == 20000


def test_sarif_export_and_zero_chr36():
    src = 'namespace S\n#guard true\ntheorem t : True := trivial\nend S\n'
    r = verify_proof_decl_axiom_parity_v8(src, "'S.t' does not depend on any axioms\n", 1)
    sarif = export_decl_axiom_parity_v8_sarif_v210(r)
    assert sarif["version"] == "2.1.0"
    assert sarif["runs"][0]["tool"]["driver"]["version"] == MODULE_VERSION_DECL_AXIOM_PARITY_V8
    assert live_chr36_scan([json.dumps(sarif)]) == 0


def test_self_test_pbt_10000():
    res = run_self_test()
    assert res["status"] == "PASS" and res["pbt_trials"] == 10000 and res["min_separation_gap_bps"] >= 19993
    assert is_parity_clean_v8(ParityInputsV8(28, 28, 28, 0, 0, 0, 0, 0, 0, 0, 0)) is True
    assert score_decl_axiom_parity_v8(ParityInputsV8(28, 28, 28, 0, 0, 0, 0, 0, 0, 0, 0)) == 20000
