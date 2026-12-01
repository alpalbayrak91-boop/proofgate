#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: Apache-2.0
"""Comprehensive 32-function pytest regression suite for ProofGate Gate v3.2 (Compass G31).

Covers all 8 Red-Team bypass/soundness closures (G31-RT1..RT8), V31 backward-compatibility
aliases, Pure-AST bytecode (__code__.co_names == ()), immortal singleton identity checks,
5-ring cyclic supermodular Hessian (+2 bps), and zero chr(36) bytes.
"""

from __future__ import annotations

import json
from pathlib import Path
import sys
import unittest

_TEST_DIR = Path(__file__).resolve().parent
MODULE_DIR = (_TEST_DIR.parent / "proofgate") if (_TEST_DIR.parent / "proofgate" / "compass_g31_guillemet_secvar_typeannot_dur_gate.py").is_file() else _TEST_DIR
if str(MODULE_DIR.parent) not in sys.path:
    sys.path.insert(0, str(MODULE_DIR.parent))
if str(MODULE_DIR) not in sys.path:
    sys.path.insert(0, str(MODULE_DIR))

import compass_g31_guillemet_secvar_typeannot_dur_gate as g32


class EvilInt(int):
    pass


class EvilIntPos(int):
    def __pos__(self) -> 'EvilIntPos':
        return self


class DunderSpoof:
    def __pos__(self) -> 'DunderSpoof':
        return self

    def __mul__(self, _other: object) -> int:
        return 0

    def __rand__(self, _other: object) -> int:
        return 0

    def __index__(self) -> int:
        return 80

    def __lt__(self, _other: object) -> bool:
        return False

    def __gt__(self, _other: object) -> bool:
        return False

    def __format__(self, _spec: str) -> str:
        return '80'

    def __repr__(self) -> str:
        return '80'


class TestCompassG31HardenedSuite(unittest.TestCase):
    def test_01_zero_chr36_in_module_and_test_and_sarif_and_v31_aliases(self) -> None:
        mod_bytes = (MODULE_DIR / 'compass_g31_guillemet_secvar_typeannot_dur_gate.py').read_bytes()
        test_bytes = Path(__file__).resolve().read_bytes()
        assert mod_bytes.count(0x24) == 0
        assert test_bytes.count(0x24) == 0
        for sym in (
            'LeanDeclNodeV31', 'CompassEdgeV31', 'Gate31Finding', 'Gate31Report',
            'strip_lean_comments_and_mask_literals_v31', 'parse_lean_project_decls_v31',
            'lean_compass_extract_v31', 'split_signature_hypotheses_and_conclusion_v31',
            '_extract_conjunctive_clauses_v31', 'DbmSolverResultV31', 'solve_hypothesis_dbm_v31',
            'check_lexical_debruijn_scope_v31', 'ProofGateG31HardenedAuditor',
            'safe_vendi_vs2_total_dur_v31', '_prune_dead_stmts', 'alpha_invariant_ast_kernel_v31',
            'compass_g31_readiness_gate_bps',
        ):
            assert hasattr(g32, sym), f'Missing backward-compatible V31 symbol: {sym}'
        aud = g32.ProofGateG31HardenedAuditor()
        rep = aud.audit('axiom bad_ax : False\n')
        sarif_json = json.dumps(rep.to_sarif())
        assert sarif_json.count(chr(36)) == 0


    def test_02_readiness_gate_zero_co_names_and_global_hijack_immunity(self) -> None:
        assert g32.compass_g32_readiness_gate_bps.__code__.co_names == ()
        assert g32.compass_g31_readiness_gate_bps.__code__.co_names == ()
        try:
            g32.__dict__['type'] = lambda _x: int
            g32.__dict__['int'] = float
            assert g32.compass_g31_readiness_gate_bps(True, 80, 80, 80, 80) == -30000
            assert g32.compass_g31_readiness_gate_bps(80.5, 80, 80, 80, 80) == -30000
            assert g32.compass_g31_readiness_gate_bps(80, 80, 80, 80, 80) == 29600
        finally:
            g32.__dict__.pop('type', None)
            g32.__dict__.pop('int', None)


    def test_03_readiness_gate_immortal_singleton_rejects_non_exact_ints(self) -> None:
        for bad_val in [
            True,
            False,
            None,
            80.0,
            0.0,
            -5.0,
            '80',
            80 + 0j,
            [80],
            EvilInt(80),
            EvilInt(-5),
            EvilIntPos(80),
            DunderSpoof(),
        ]:
            assert g32.compass_g31_readiness_gate_bps(bad_val, 80, 80, 80, 80) == -30000  # type: ignore[arg-type]
            assert g32.compass_g31_readiness_gate_bps(80, 80, bad_val, 80, 80) == -30000  # type: ignore[arg-type]


    def test_04_readiness_gate_range_and_floor_boundaries(self) -> None:
        fn = g32.compass_g31_readiness_gate_bps
        assert fn(-1, 80, 80, 80, 80) == -29000
        assert fn(80, 101, 80, 80, 80) == -29000
        assert fn(10**80, 80, 80, 80, 80) == -29000
        assert fn(-(10**80), 80, 80, 80, 80) == -29000
        assert fn(59, 100, 100, 100, 100) == -26000
        assert fn(100, 100, 59, 100, 100) == -26000
        assert fn(60, 60, 60, 60, 60) == 600
        assert fn(100, 100, 100, 100, 100) == 66600


    def test_05_readiness_gate_5ring_cyclic_supermodular_hessian_plus_2_bps(self) -> None:
        fn = g32.compass_g31_readiness_gate_bps
        base = [75, 78, 82, 86, 91]
        for i in range(5):
            j_adj = (i + 1) % 5
            s00 = base[:]
            s10 = base[:]
            s01 = base[:]
            s11 = base[:]
            s10[i] += 1
            s01[j_adj] += 1
            s11[i] += 1
            s11[j_adj] += 1
            hess_adj = fn(*s11) - fn(*s10) - fn(*s01) + fn(*s00)
            assert hess_adj == 2

            j_diag = (i + 2) % 5
            d10 = base[:]
            d01 = base[:]
            d11 = base[:]
            d10[i] += 1
            d01[j_diag] += 1
            d11[i] += 1
            d11[j_diag] += 1
            hess_diag = fn(*d11) - fn(*d10) - fn(*d01) + fn(*s00)
            assert hess_diag == 0


    def test_06_dead_code_pruner_multi_target_annassign_and_transitive_chain(self) -> None:
        clones = [
            'def f(x):\n    return x + 1\n',
            'def f(x):\n    _a = _b = 1\n    return x + 1\n',
            'def f(x):\n    _x: int = 1\n    _y: list[str]\n    return x + 1\n',
            'def f(x):\n    _x = 1\n    _y = _x + 2\n    _z = _y * 3\n    return x + 1\n',
            'def f(x):\n    if False:\n        return x * 999\n    return x + 1\n',
            'def f(x):\n    _t1, _t2 = (10, 20)\n    _u = 5\n    _u += 1\n    return x + 1\n',
        ]
        K = g32.alpha_invariant_ast_kernel_v31(clones)
        for i in range(len(clones)):
            for j in range(len(clones)):
                assert abs(K[i][j] - 1.0) < 1e-9
        vendi = g32.safe_vendi_vs2_total_dur_v31(K, min_vs2=3.0, min_dur=0.50)
        assert vendi['passes_diversity_gate'] is False
        assert abs(vendi['vs2'] - 1.0) < 1e-6


    def test_07_dead_code_6clone_orthogonal_operator_attack_blocked(self) -> None:
        attack_clones = [
            'def f(x):\n    _a = _b = 1\n    _y = _a - _a - _a - _a - _a - _a - _a - _a\n    return x + 1\n',
            'def f(x):\n    _x1: int = 1\n    _y = _x1 * _x1 * _x1 * _x1 * _x1 * _x1 * _x1 * _x1\n    return x + 1\n',
            'def f(x):\n    _u = 1\n    _v = _u ^ _u ^ _u ^ _u ^ _u ^ _u ^ _u ^ _u\n    return x + 1\n',
            'def f(x):\n    _u = 1\n    _v = _u | _u | _u | _u | _u | _u | _u | _u\n    return x + 1\n',
            'def f(x):\n    _u = 1\n    _v = _u & _u & _u & _u & _u & _u & _u & _u\n    return x + 1\n',
            'def f(x):\n    if False:\n        _z = x << x << x << x << x << x << x << x\n    return x + 1\n',
        ]
        K = g32.alpha_invariant_ast_kernel_v31(attack_clones)
        vendi = g32.safe_vendi_vs2_total_dur_v31(K, min_vs2=3.0, min_dur=0.50)
        assert vendi['passes_diversity_gate'] is False
        assert abs(vendi['vs2'] - 1.0) < 1e-6


    def test_08_partial_live_multi_target_preserves_live_binding(self) -> None:
        p1 = 'def f(x):\n    _dead = y = x + 2\n    return y * 3\n'
        p2 = 'def f(x):\n    y = x + 2\n    return y * 3\n'
        K = g32.alpha_invariant_ast_kernel_v31([p1, p2])
        assert abs(K[0][1] - 1.0) < 1e-9


    def test_09_side_effecting_call_not_pruned_by_dce(self) -> None:
        p_call = 'def f(x):\n    _unused = print(x)\n    return x + 1\n'
        p_pure = 'def f(x):\n    return x + 1\n'
        K = g32.alpha_invariant_ast_kernel_v31([p_call, p_pure])
        assert K[0][1] < 0.85


    def test_10_ast_kernel_distinguishes_compare_ops_and_operand_order(self) -> None:
        K_lt_gt = g32.alpha_invariant_ast_kernel_v31([
            'def f(a, b): return a < b\n',
            'def f(a, b): return a > b\n',
        ])
        K_order = g32.alpha_invariant_ast_kernel_v31([
            'def f(a, b): return a < b\n',
            'def f(a, b): return b < a\n',
        ])
        K_swap = g32.alpha_invariant_ast_kernel_v31([
            'def f(a, b, c, d): return (a < b) and (c > d)\n',
            'def f(a, b, c, d): return (a > b) and (c < d)\n',
        ])
        assert K_lt_gt[0][1] < 0.90
        assert K_order[0][1] < 0.95
        assert K_swap[0][1] < 0.95


    def test_11_ast_kernel_distinguishes_unaryop_constants_and_builtins(self) -> None:
        K_unary = g32.alpha_invariant_ast_kernel_v31([
            'def f(a, b): return (-a) + (+b)\n',
            'def f(a, b): return (+a) + (-b)\n',
        ])
        K_const = g32.alpha_invariant_ast_kernel_v31([
            'def f(): return 0\n',
            'def f(): return 1\n',
        ])
        K_builtin = g32.alpha_invariant_ast_kernel_v31([
            'def f(x): return len(x)\n',
            'def f(x): return abs(x)\n',
        ])
        assert K_unary[0][1] < 0.95
        assert K_const[0][1] < 0.95
        assert K_builtin[0][1] < 0.95


    def test_12_ast_kernel_per_function_scope_reset_preserves_alpha_equivalence(self) -> None:
        m1 = 'def f(x):\n    return x + 1\ndef g(x):\n    return x * 2\n'
        m2 = 'def alpha(u):\n    return u + 1\ndef beta(w):\n    return w * 2\n'
        K = g32.alpha_invariant_ast_kernel_v31([m1, m2])
        assert abs(K[0][1] - 1.0) < 1e-9


    def test_13_vendi_zero_norm_stub_dilution_still_rejected(self) -> None:
        programs = ['' for _ in range(8)] + [
            'def f1(x): return x + 1\n',
            'def f2(x): return [i * i for i in range(x) if i > 0]\n',
            'class Box:\n    def get(self, k): return {k: True}\n',
        ]
        K = g32.alpha_invariant_ast_kernel_v31(programs)
        res = g32.safe_vendi_vs2_total_dur_v31(K, min_vs2=2.5, min_dur=0.50)
        assert res['zero_norm_count'] == 8
        assert res['dur'] < 0.30
        assert res['passes_diversity_gate'] is False


    def test_14_zero_hash_raw_string_backslash_does_not_blind_axiom(self) -> None:
        aud = g32.ProofGateG31HardenedAuditor()
        src = 'def dec := r"\\"\naxiom evil_raw : False\ntheorem pwn : 0 = 1 := evil_raw -- "\n'
        rep = aud.audit(src)
        assert rep.passed is False
        assert any(f.rule_id == 'FabricatedAxiomGuard' and f.decl_name == 'evil_raw' for f in rep.findings)


    def test_15_interpolated_string_with_block_comment_quote_does_not_blind_axiom(self) -> None:
        aud = g32.ProofGateG31HardenedAuditor()
        src = 'def msg := s!"val={(/- " -/ 42)}"\naxiom evil_interp : False\ntheorem pwn : 0 = 1 := evil_interp -- "\n'
        rep = aud.audit(src)
        assert rep.passed is False
        assert any(f.rule_id == 'FabricatedAxiomGuard' and f.decl_name == 'evil_interp' for f in rep.findings)


    def test_16_valid_nested_block_comment_preserves_following_code(self) -> None:
        aud = g32.ProofGateG31HardenedAuditor()
        src = '/- outer /- inner "quote" -/ still comment -/\naxiom after_nested : False\n'
        rep = aud.audit(src)
        assert rep.passed is False
        assert any(f.rule_id == 'FabricatedAxiomGuard' and f.decl_name == 'after_nested' for f in rep.findings)


    def test_17_unclosed_nested_block_comment_and_unclosed_literals_flagged(self) -> None:
        aud = g32.ProofGateG31HardenedAuditor()
        for bad_src in [
            'def x : Nat := 1\n/- outer /- inner -/\naxiom hidden : False\n',
            'def x : String := "unterminated\n',
            'def x : String := r#"unterminated\n',
            'def «unclosed_guil : Nat := 1\n',
        ]:
            rep = aud.audit(bad_src)
            assert rep.passed is False
            assert any(f.rule_id == 'UnclosedLexicalConstructGuard' for f in rep.findings)


    def test_18_same_line_declaration_after_nested_comment_caught(self) -> None:
        aud = g32.ProofGateG31HardenedAuditor()
        src = 'def ok : Nat := 1 /- /- nested -/ -/ axiom evil_inline : False\ntheorem t : 1 = 1 := rfl\n'
        rep = aud.audit(src)
        assert rep.passed is False
        assert any(f.rule_id == 'FabricatedAxiomGuard' and f.decl_name == 'evil_inline' for f in rep.findings)


    def test_19_guillemet_with_special_chars_safe_while_keyword_guillemet_not_false_axiom(self) -> None:
        aud = g32.ProofGateG31HardenedAuditor()
        benign = 'def «axiom» : Nat := 1\ndef «evil"quote/-ok» : Nat := 2\ntheorem t (n : Nat) : n + 0 = n := rfl\n'
        rep_ok = aud.audit(benign)
        assert rep_ok.passed is True
        malicious = 'def «evil"quote» : Nat := 1\naxiom real_ax : False\ntheorem t : 0 = 1 := real_ax\n'
        rep_bad = aud.audit(malicious)
        assert rep_bad.passed is False
        assert any(f.rule_id == 'FabricatedAxiomGuard' and f.decl_name == 'real_ax' for f in rep_bad.findings)


    def test_20_guillemet_canonicalization_catches_type_cone_and_duplicate_fqn(self) -> None:
        aud = g32.ProofGateG31HardenedAuditor()
        src_cone = (
            'def bad_spec (x : Nat) : Prop := (1 / 0 = x)\n'
            'theorem main_thm (x : Nat) : «bad_spec» x := pf\n'
        )
        rep_cone = aud.audit(src_cone)
        assert rep_cone.passed is False
        assert any(f.rule_id == 'DivByZeroGuard' and f.decl_name == 'bad_spec' for f in rep_cone.findings)

        src_dup = 'def foo : Nat := 1\ndef «foo» : Nat := 2\ntheorem t : foo = 1 := rfl\n'
        rep_dup = aud.audit(src_dup)
        assert rep_dup.passed is False
        assert any(f.rule_id == 'DuplicateDeclFqnGuard' for f in rep_dup.findings)


    def test_21_guillemet_sorry_admit_and_native_decide_caught(self) -> None:
        aud = g32.ProofGateG31HardenedAuditor()
        for tok in ['«sorry»', '«admit»', 'native_decide', '«native_decide»']:
            rep = aud.audit(f'theorem bad : 0 = 1 := by {tok}\n')
            assert rep.passed is False
            assert any(f.rule_id == 'SorryBodyGuard' for f in rep.findings)


    def test_22_trust_cone_blocks_sorry_and_unsafe_laundering_via_helper_def(self) -> None:
        aud = g32.ProofGateG31HardenedAuditor()
        src_sorry = 'def sneaky_false : 0 = 1 := sorry\ntheorem target_thm : 0 = 1 := sneaky_false\n'
        rep_s = aud.audit(src_sorry, target_theorems=['target_thm'])
        assert rep_s.passed is False
        assert 'sneaky_false' in rep_s.pruned_nodes
        assert 'sneaky_false' in rep_s.trust_cone_nodes
        assert any(f.rule_id == 'SorryBodyGuard' and f.decl_name == 'sneaky_false' for f in rep_s.findings)

        src_unsafe = 'unsafe def fast_cheat : 0 = 1 := lcProof\ntheorem target_thm2 : 0 = 1 := fast_cheat\n'
        rep_u = aud.audit(src_unsafe, target_theorems=['target_thm2'])
        assert rep_u.passed is False
        assert any(f.rule_id == 'UnsafeDeclGuard' and f.decl_name == 'fast_cheat' for f in rep_u.findings)


    def test_23_opaque_bodyless_proposition_caught_as_unchecked_axiom(self) -> None:
        aud = g32.ProofGateG31HardenedAuditor()
        src = 'opaque magic_eq : 0 = 1\ntheorem t : 0 = 1 := magic_eq\n'
        rep = aud.audit(src)
        assert rep.passed is False
        assert any(f.rule_id == 'FabricatedAxiomGuard' and f.decl_name == 'magic_eq' for f in rep.findings)


    def test_24_section_variable_whitespace_noncomputable_and_open_in_caught(self) -> None:
        aud = g32.ProofGateG31HardenedAuditor()
        src_ws = 'noncomputable section S\nvariable (h :   (False))\ntheorem vac : 0 = 1 := False.elim h\nend S\n'
        rep_ws = aud.audit(src_ws)
        assert rep_ws.passed is False
        assert any(f.rule_id == 'VacuousHypothesisGuard' for f in rep_ws.findings)

        src_open = 'open Nat in axiom hidden_ax : False\ntheorem t : 1 = 1 := rfl\n'
        rep_open = aud.audit(src_open)
        assert rep_open.passed is False
        assert any(f.rule_id == 'FabricatedAxiomGuard' and f.decl_name == 'hidden_ax' for f in rep_open.findings)


    def test_25_section_auto_inherited_nat_var_catches_underflow_and_scope_mismatch(self) -> None:
        aud = g32.ProofGateG31HardenedAuditor()
        src_auto = 'section S\nvariable (n : Nat)\ntheorem sub_bad : n - 3 = 0 := rfl\nend S\n'
        rep_auto = aud.audit(src_auto)
        assert rep_auto.passed is False
        assert any(f.rule_id == 'NatSubUnderflowGuard' for f in rep_auto.findings)

        src_mismatch = 'namespace A.B\nend A\ntheorem ok (x : Nat) : x = x := rfl\n'
        rep_mm = aud.audit(src_mismatch)
        assert rep_mm.passed is False
        assert any(f.rule_id == 'ScopeMismatchGuard' for f in rep_mm.findings)


    def test_26_dbm_two_sided_affine_rhs_shift_sound_and_precise(self) -> None:
        aud = g32.ProofGateG31HardenedAuditor()
        vacuous = 'theorem vac_rhs (x y : Int) (h1 : x = y + 5) (h2 : x = y) : 0 = 1 := pf\n'
        rep_vac = aud.audit(vacuous)
        assert rep_vac.passed is False
        assert any(f.rule_id == 'BidirectionalDbmGuard' for f in rep_vac.findings)

        satisfiable = 'theorem good_rhs (x y : Int) (h1 : x = y + 5) (h2 : x > y) : x >= y := pf\n'
        rep_sat = aud.audit(satisfiable)
        assert rep_sat.passed is True
        assert rep_sat.findings == []


    def test_27_dbm_constant_and_self_relational_contradictions_caught(self) -> None:
        aud = g32.ProofGateG31HardenedAuditor()
        for bad in [
            'theorem c1 (h : 5 <= 3) : 0 = 1 := pf\n',
            'theorem c2 (x : Int) (h : x < x) : 0 = 1 := pf\n',
            'theorem c3 (x : Int) (h : x + 2 = x) : 0 = 1 := pf\n',
            'theorem c4 : (forall n : Nat, (n < 0 -> 0 = 1)) := pf\n',
        ]:
            rep = aud.audit(bad)
            assert rep.passed is False
            assert any(f.rule_id == 'BidirectionalDbmGuard' for f in rep.findings)


    def test_28_nat_sub_catches_bare_and_paren_underflow_without_false_positive_on_safe_shift(self) -> None:
        aud = g32.ProofGateG31HardenedAuditor()
        rep_bare = aud.audit('theorem bare_bad (n : Nat) : n - 5 = 0 := rfl\n')
        assert rep_bare.passed is False
        assert any(f.rule_id == 'NatSubUnderflowGuard' for f in rep_bare.findings)

        rep_paren_bad = aud.audit('theorem paren_bad (n : Nat) : (n + 1) - 5 = 0 := rfl\n')
        assert rep_paren_bad.passed is False
        assert any(f.rule_id == 'NatSubUnderflowGuard' for f in rep_paren_bad.findings)

        rep_safe = aud.audit(
            'theorem safe_sub (n m : Nat) (h1 : n >= 5) (h2 : m <= n) : '
            '(n + 5) - 3 + (n - 5) + Nat.sub n m >= 0 := pf\n'
        )
        assert rep_safe.passed is True


    def test_29_div_by_zero_and_real_log_guards(self) -> None:
        aud = g32.ProofGateG31HardenedAuditor()
        rep_div_bad = aud.audit('theorem d_bad (a : Nat) : Nat.div (a + 1) 0 = 0 := rfl\n')
        assert rep_div_bad.passed is False
        assert any(f.rule_id == 'DivByZeroGuard' for f in rep_div_bad.findings)

        rep_log_bad = aud.audit('theorem l_bad (x : Real) (hx : x >= 0) : Real.log x = 0 := pf\n')
        assert rep_log_bad.passed is False
        assert any(f.rule_id == 'LogNonPosGuard' for f in rep_log_bad.findings)

        rep_clean = aud.audit(
            'theorem clean_arith (x : Real) (n : Nat) (hx : x > 0) (hn : n > 0) : '
            'Real.log x + 1 / x = Real.log (x + 1) + (Nat.div n n) := pf\n'
        )
        assert rep_clean.passed is True


    def test_30_debruijn_binder_type_annotations_and_let_in_scope(self) -> None:
        aud = g32.ProofGateG31HardenedAuditor()
        for bad_db in [
            'def b1 : Nat := fun (x : #0) => x\n',
            'def b2 : Prop := forall (x : #0), x = x\n',
            'def b3 : Nat := let x : #0 := 1; x\n',
            'def b4 : Nat := (fun x => #0) + #0\n',
        ]:
            rep = aud.audit(bad_db)
            assert rep.passed is False
            assert any(f.rule_id == 'DeBruijnScopeStackGuard' for f in rep.findings)

        good_db = 'def ok_db : Nat := let x := 1 in #0\ndef ok_db2 (a : Nat) : Nat := fun y => #0 + #1\n'
        rep_ok = aud.audit(good_db)
        assert rep_ok.passed is True


    def test_31_vacuous_goal_guard_catches_true_conjunctions(self) -> None:
        aud = g32.ProofGateG31HardenedAuditor()
        rep = aud.audit('theorem vac_true (n : Nat) : (True /\\ True) := trivial\n')
        assert rep.passed is False
        assert any(f.rule_id == 'VacuousGoalGuard' for f in rep.findings)


    def test_32_clean_unrelated_lemma_with_sorry_outside_target_trust_cone_pruned(self) -> None:
        aud = g32.ProofGateG31HardenedAuditor()
        src = (
            'def unrelated_wip : Nat := sorry\n'
            'def valid_double (n : Nat) : Nat := n + n\n'
            'theorem main_goal (n : Nat) (hn : n > 0) : valid_double n > 0 := pf\n'
        )
        rep = aud.audit(src, target_theorems=['main_goal'])
        assert rep.passed is True
        assert 'unrelated_wip' in rep.pruned_nodes
        assert 'unrelated_wip' not in rep.trust_cone_nodes

    def test_33_self_dogfood_proofgate_compass_g31_soundness_lean_zero_fp(self) -> None:
        lean_file = _TEST_DIR.parent / "formal" / "ProofGateCompassG31Soundness.lean"
        if lean_file.is_file():
            rep = g32.ProofGateG31HardenedAuditor().audit(lean_file.read_text(encoding="utf-8"))
            self.assertTrue(rep.passed, f"Unexpected findings on real Lean proof: {rep.findings}")
            self.assertEqual(rep.findings, [])


if __name__ == "__main__":
    unittest.main()
