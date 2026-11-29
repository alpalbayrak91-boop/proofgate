#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Pytest suite for ProofGate Gate 3.6 (vitrin/proofgate_g36_gobble_vns_nonlinear_egraph_vendi.py)."""
from __future__ import annotations

import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
VITRIN = ROOT / "vitrin"
FORMAL = ROOT / "formal" / "ProofGateG36GobbleVnsNonlinearSoundness.lean"
if str(VITRIN) not in sys.path:
    sys.path.insert(0, str(VITRIN))

import proofgate_g36_gobble_vns_nonlinear_egraph_vendi as g36


def test_full_g36_benchmark_passes():
    res = g36.run_g36_benchmark()
    assert res["status"] == "PASS"
    assert res["g36_new12_caught"] == "12/12"
    assert res["g36_new8_clean_fp"] == "0/8"
    assert res["gobble_unfaithful_caught"] == "4/4"
    assert res["gobble_faithful_pass"] == "4/4"
    assert res["pbt_25000_violations"] == 0
    assert 4000 <= res["gate_g36_bps"] <= 10000
    assert res["kural3_chr36_count"] == 0


def test_modifier_prefixed_kernel_escapes_caught():
    for src in (
        "private axiom ax1 : False",
        "protected axiom ax2 : False",
        "local axiom ax3 : False",
        "private unsafe def u1 : Nat := 0",
        "noncomputable unsafe def u2 : Nat := 0",
    ):
        ws = g36.audit_lean_declaration_g36("mod_esc", src)
        assert any(w.taint_level == g36.TAINT_KERNEL_ESCAPE for w in ws), src


def test_innermost_scope_shadowing_beats_outer_pos_let():
    bad1 = "theorem t : (let x : Real := 2; let x : Real := 0; 1 / x) = 0 := by norm_num"
    bad2 = "theorem t : (let x : Real := 2; (fun x : Real => 1 / x) 0) = 0 := by norm_num"
    clean1 = "theorem t : (let x : Real := 0; (let x : Real := 2; 1 / x)) = 1 / 2 := by norm_num"
    assert len(g36.audit_lean_declaration_g36("bad1", bad1)) > 0
    assert len(g36.audit_lean_declaration_g36("bad2", bad2)) > 0
    assert len(g36.audit_lean_declaration_g36("clean1", clean1)) == 0


def test_int_tdiv_fdiv_and_real_logb_guards():
    assert len(g36.audit_lean_declaration_g36("tdiv0", "theorem t (a : Int) : Int.tdiv a 0 = 0 := by omega")) > 0
    assert len(g36.audit_lean_declaration_g36("fdiv0", "theorem t (a : Int) : Int.fdiv a 0 = 0 := by omega")) > 0
    assert len(g36.audit_lean_declaration_g36("logb1", "theorem t (x : Real) (hx : 0 < x) : Real.logb 1 x = 0 := by simp")) > 0
    assert len(g36.audit_lean_declaration_g36("logb_ok", "theorem c (b x : Real) (hb : 1 < b) (hx : 0 < x) : Real.logb b x + 1 > Real.logb b x := by linarith")) == 0


def test_nonlinear_and_modular_vacuity():
    assert len(g36.audit_lean_declaration_g36("sq", "theorem t (x : Real) (h : x ^ 2 < 0) : False := by nlinarith")) > 0
    assert len(g36.audit_lean_declaration_g36("abs", "theorem t (x : Real) (h : |x| < 0) : False := by linarith")) > 0
    assert len(g36.audit_lean_declaration_g36("exp", "theorem t (x : Real) (h : Real.exp x <= 0) : False := by linarith")) > 0
    assert len(g36.audit_lean_declaration_g36("mod", "theorem t (n : Nat) (h1 : n % 2 = 0) (h2 : n % 2 = 1) : False := by omega")) > 0
    assert g36._check_nonlinear_vacuity_atom("z ^ 2 < 0", {"z": "Complex"}) is None


def test_gobble_multi_answer_unfaithfulness_probe():
    assert not g36.shadow_pass_probe_g36("g1", "theorem t (n : Nat) : True := trivial")["sa_pass"]
    assert not g36.shadow_pass_probe_g36("g2", "theorem t : \u2203 ans : Nat, True := \u27e80, trivial\u27e9")["sa_pass"]
    assert not g36.shadow_pass_probe_g36("g3", "theorem t (x : Real) : x = x := rfl")["sa_pass"]
    assert g36.shadow_pass_probe_g36("ok", "theorem c (x : Real) (hx : x < 0) : x / x = 1 := by field_simp")["sa_pass"]


def test_egraph_clones_and_vns2_exact_parity():
    clones = ["def f(a):\n    return a\n", "def f(x):\n    return x ^ 0\n", "def f(y):\n    return y | 0\n", "def f(z):\n    return z & z\n"]
    res = g36.compute_egraph_vendi_vns2_g36(clones)
    assert abs(res["vs2"] - 1.0) < 1e-6
    assert res["structural_disorder_bps"] == 0
    archive = ["def f1(a, b):\n    return max(a, b)\n", "def f2(a, b):\n    return a * a + b * b\n", "def f3(a, b):\n    return abs(a - b)\n"]
    v_dup = g36.vendi_novelty_score_vns2_g36(archive, "def dup(x, y):\n    return x if x > y else y\n")
    v_new = g36.vendi_novelty_score_vns2_g36(archive, "def nov(a, b, m):\n    return (a ^ b) % m\n")
    assert v_new["vns2"] > 0.0 > v_dup["vns2"]
    assert v_dup["parity_diff"] < 1e-12
    assert v_new["parity_diff"] < 1e-12


def test_gate_g36_bps_fail_closed_and_supermodular():
    assert g36.gate_g36_bps.__code__.co_names == ()
    assert g36.gate_g36_bps(None, 10000, 10000, 10000, 50000) == -29000
    assert g36.gate_g36_bps(True, 10000, 10000, 10000, 50000) == -29000
    assert g36.gate_g36_bps(1, 10000.0, 10000, 10000, 50000) == -29000
    assert g36.gate_g36_bps(0, 10000, 10000, 10000, 50000) == -28000
    assert 4000 <= g36.gate_g36_bps(1, 10000, 10000, 10000, 49080) <= 10000


def test_v361_hardening_interpolated_sorry_csimp_wae_and_letin_shadow():
    assert any(w.taint_level == g36.TAINT_KERNEL_ESCAPE for w in g36.audit_lean_declaration_g36("h1", 'def msg : String := s!"{(sorry : Nat)}"'))
    assert any(w.taint_level == g36.TAINT_KERNEL_ESCAPE for w in g36.audit_lean_declaration_g36("h2", "@[csimp] theorem bad_csimp : id = id := rfl"))
    assert any(w.taint_level == g36.TAINT_KERNEL_ESCAPE for w in g36.audit_lean_declaration_g36("h3", "set_option warningAsError false\ntheorem t : 1 = 1 := rfl"))
    assert any(w.rule_id == "PG-G36-JUNK-LOG" for w in g36.audit_lean_declaration_g36("h4", "theorem t : (let x : Real := 2; let x : Real := 0 in Real.log x) = 0 := by rfl"))
    assert any(w.rule_id == "PG-G36-JUNK-DIVZERO" for w in g36.audit_lean_declaration_g36("h5", "theorem t : (let x : Real := 2; let x : Real := 0 in 1 / x) = 0 := by norm_num"))


def test_v361_hardening_multi_site_else_and_have_occurrence_accuracy():
    ws_log = g36.audit_lean_declaration_g36("h6", "theorem t (x y : Real) : (if x <= 0 then 0 else Real.log x + Real.log y) = 0 := by rfl")
    assert len(ws_log) == 1 and ws_log[0].rule_id == "PG-G36-JUNK-LOG"
    ws_sqrt = g36.audit_lean_declaration_g36("h7", "theorem t (x y : Real) : (if x < 0 then 0 else Real.sqrt x + Real.sqrt y) = 0 := by rfl")
    assert len(ws_sqrt) == 1 and ws_sqrt[0].rule_id == "PG-G36-JUNK-SQRT-NEG"
    ws_sub = g36.audit_lean_declaration_g36("h8", "theorem t (n m : Nat) : 0 <= 1 := by\n  have h : 5 <= n := by omega\n  have k := (n - 5) + (m - 10)\n  omega")
    assert len(ws_sub) == 1 and ws_sub[0].rule_id == "PG-G36-JUNK-NATSUB-CONST"


def test_lean436_soundness_file_compiles_zero_sorry():
    assert FORMAL.exists()
    assert FORMAL.read_bytes().count(36) == 0
    proc = subprocess.run(
        ["lean", "--trust=0", "-DwarningAsError=true", str(FORMAL)],
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr
    assert "sorryAx" not in proc.stdout
    assert proc.stdout.count("depends on axioms") + proc.stdout.count("does not depend on any axioms") == 27
