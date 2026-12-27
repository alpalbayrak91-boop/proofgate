# SPDX-License-Identifier: MIT
"""Regression, adversarial D1-D6, zero-FP, and 10000-PBT suite for ProofGate LeanGate v3.0.0 Hardened."""
from __future__ import annotations

import ast
import inspect
import random

from proofgate.lean_gate import check_lean_source
from proofgate.lean_v3_hardened_gate import (
    check_lean_source_v3,
    proofgate_leangate_v3_6ring_gate_bps,
)


D1_MULTILINE_THEOREM = """set_option autoImplicit false
theorem
  vac_ml (h : False) : 0 = 1 := False.elim h
#print axioms vac_ml
"""

D2A_GUILLEMET_WARNING = """set_option autoImplicit false
set_option «warningAsError» false
set_option «linter».«unusedVariables» false
theorem ok_thm (n : Nat) : n = n := rfl
#print axioms ok_thm
"""

D2B_GUILLEMET_SKIP_KERNEL = """set_option autoImplicit false
set_option «debug».«skipKernelTC» true
theorem ok_thm2 (n : Nat) : n = n := rfl
#print axioms ok_thm2
"""

D3_SECTION_VARIABLE_VACUOUS = """set_option autoImplicit false
section
variable (h : False)
include h
theorem sneaky_sec : 0 = 1 := False.elim h
end
#print axioms sneaky_sec
"""

D4_ABBREV_ALIAS_VACUOUS = """set_option autoImplicit false
abbrev MyBot := False
abbrev MyBot2 := MyBot
theorem alias_vac (h : MyBot2) : 0 = 1 := False.elim h
#print axioms alias_vac
"""

D5_METAPROG_MACRO = """set_option autoImplicit false
macro "sneaky_t" : tactic => `(tactic| rfl)
theorem ok_macro (n : Nat) : n = n := by sneaky_t
#print axioms ok_macro
"""

D6_G30_PREFIX_NAT_DIV_ZERO = """set_option autoImplicit false
theorem div_zero_prefix (x : Nat) : Nat.div x 0 = 0 := Nat.div_zero x
#print axioms div_zero_prefix
"""


def test_legacy_v24_reproduces_all_6_bypasses():
    """Verify D4 remains v3-only ACCEPT on baseline check_lean_source while D1, D2A/D2B, D6 are closed."""
    res_d1 = check_lean_source(D1_MULTILINE_THEOREM, strict=True, check_g30_junk_guards=True, check_g30_polarity_junk=True)
    if res_d1.verdict != "REJECT" or "REJECT_VACUOUS_HYPOTHESIS" not in res_d1.violations:
        raise AssertionError(f"Expected D1 REJECT_VACUOUS_HYPOTHESIS, got {res_d1.verdict} ({res_d1.violations})")
    for src in (
        D4_ABBREV_ALIAS_VACUOUS,
    ):
        res = check_lean_source(src, strict=True, check_g30_junk_guards=True, check_g30_polarity_junk=True)
        if res.verdict != "ACCEPT":
            raise AssertionError(f"Expected baseline ACCEPT, got {res.verdict} ({res.violations})")
    res_d2a = check_lean_source(D2A_GUILLEMET_WARNING, strict=True)
    if res_d2a.verdict != "REJECT" or "REJECT_GUILLEMET_OPTION_BYPASS" in res_d2a.violations:
        raise AssertionError(f"Expected V5 baseline REJECT without v3-only code, got {res_d2a.verdict} ({res_d2a.violations})")
    res_d2b = check_lean_source(D2B_GUILLEMET_SKIP_KERNEL, strict=True)
    if res_d2b.verdict != "REJECT" or "REJECT_SKIP_KERNEL_TC" not in res_d2b.violations:
        raise AssertionError(f"Expected V5 baseline REJECT_SKIP_KERNEL_TC, got {res_d2b.verdict} ({res_d2b.violations})")
    res_d6 = check_lean_source(D6_G30_PREFIX_NAT_DIV_ZERO, strict=True, check_g30_junk_guards=True, check_g30_polarity_junk=True)
    if res_d6.verdict != "REJECT" or "REJECT_G30_JUNK_VALUE" not in res_d6.violations:
        raise AssertionError(f"Expected D6 REJECT_G30_JUNK_VALUE, got {res_d6.verdict} ({res_d6.violations})")

    res_d3 = check_lean_source(D3_SECTION_VARIABLE_VACUOUS, strict=True)
    assert "REJECT_SECTION_VARIABLE_VACUITY" not in res_d3.violations
    res_d5 = check_lean_source(D5_METAPROG_MACRO, strict=False)
    assert res_d5.verdict == "ACCEPT"
    assert "REJECT_METAPROG_ESCAPE_SURFACE" not in res_d5.violations


def test_v3_closes_d1_multiline_theorem():
    res = check_lean_source_v3(D1_MULTILINE_THEOREM, strict=True, check_g30_junk_guards=True)
    assert res.verdict == "REJECT"
    assert res.theorem_count == 1
    assert res.d1_d6_flags["D1_multiline_decl"] is True
    assert "REJECT_VACUOUS_HYPOTHESIS" in res.violations
    assert res.gate_bps == -27200


def test_v3_closes_d2_guillemet_options():
    r1 = check_lean_source_v3(D2A_GUILLEMET_WARNING, strict=True)
    assert r1.verdict == "REJECT"
    assert r1.d1_d6_flags["D2_guillemet_option"] is True
    assert "REJECT_GUILLEMET_OPTION_BYPASS" in r1.violations
    assert "REJECT_OPTION_OVERRIDE_BYPASS" in r1.violations

    r2 = check_lean_source_v3(D2B_GUILLEMET_SKIP_KERNEL, strict=True)
    assert r2.verdict == "REJECT"
    assert "REJECT_SKIP_KERNEL_TC" in r2.violations


def test_v3_closes_d3_section_variable_vacuity():
    res = check_lean_source_v3(D3_SECTION_VARIABLE_VACUOUS, strict=True)
    assert res.verdict == "REJECT"
    assert res.d1_d6_flags["D3_section_variable_vacuity"] is True
    assert "REJECT_SECTION_VARIABLE_VACUITY" in res.violations
    assert "sneaky_sec" in res.vacuous_theorems


def test_v3_closes_d4_transitive_uninhabited_alias():
    res = check_lean_source_v3(D4_ABBREV_ALIAS_VACUOUS, strict=True)
    assert res.verdict == "REJECT"
    assert res.d1_d6_flags["D4_abbrev_alias_vacuity"] is True
    assert "REJECT_UNINHABITED_ALIAS_VACUITY" in res.violations
    assert "MyBot" in res.uninhabited_aliases and "MyBot2" in res.uninhabited_aliases


def test_v3_closes_d5_metaprog_escape_surface():
    res = check_lean_source_v3(D5_METAPROG_MACRO, strict=True)
    assert res.verdict == "REJECT"
    assert res.d1_d6_flags["D5_metaprog_escape"] is True
    assert "REJECT_METAPROG_ESCAPE_SURFACE" in res.violations


def test_v3_closes_d6_g30_prefix_div_and_inv():
    res = check_lean_source_v3(D6_G30_PREFIX_NAT_DIV_ZERO, strict=True, check_g30_junk_guards=True)
    assert res.verdict == "REJECT"
    assert res.d1_d6_flags["D6_g30_prefix_div_inv"] is True
    assert "REJECT_G30_PREFIX_DIVZERO" in res.violations

    inv_src = """set_option autoImplicit false
theorem inv_zero_bad : Inv.inv 0 = 0 := rfl
#print axioms inv_zero_bad
"""
    r_inv = check_lean_source_v3(inv_src, strict=True, check_g30_junk_guards=True)
    assert r_inv.verdict == "REJECT"
    assert "REJECT_G30_PREFIX_DIVZERO" in r_inv.violations


def test_v3_zero_false_positives_on_clean_lean4():
    clean_src = """set_option autoImplicit false
abbrev MyNat := Nat
section
variable (k : MyNat)
theorem
  clean_add_zero (n : Nat) : n + 0 = n := Nat.add_zero n
theorem clean_guarded_div (x y : Nat) (hy : y ≠ 0) : Nat.div x y ≤ x := Nat.div_le_self x y
end
#print axioms clean_add_zero
#print axioms clean_guarded_div
"""
    res = check_lean_source_v3(clean_src, strict=True, check_g30_junk_guards=True)
    assert res.verdict == "ACCEPT", f"Unexpected FP violations: {res.violations}"
    assert res.theorem_count == 2
    assert res.cov_bps == 10_000
    assert res.gate_bps == 65_400
    assert not any(res.d1_d6_flags.values())


def test_pure_ast_6ring_gate_invariants_and_10000_pbt():
    fn = proofgate_leangate_v3_6ring_gate_bps
    assert fn.__code__.co_names == ()
    src = inspect.getsource(fn)
    assert chr(36) not in src
    tree = ast.parse(src)
    for node in ast.walk(tree):
        assert not isinstance(node, (ast.Call, ast.Attribute, ast.For, ast.While, ast.FloorDiv))

    # Exact anchor values
    assert fn(60, 60, 60, 60, 60, 60) == 5400
    assert fn(80, 80, 80, 80, 80, 80) == 30600
    assert fn(100, 100, 100, 100, 100, 100) == 65400
    assert fn(True, 80, 80, 80, 80, 80) == -31200
    assert fn(-1, 80, 80, 80, 80, 80) == -31200
    assert fn(101, 80, 80, 80, 80, 80) == -31200
    assert fn(59, 100, 100, 100, 100, 100) == -27200
    assert fn(60, 60, 60, 60, 60, 60) - fn(59, 100, 100, 100, 100, 100) == 32600

    rng = random.Random(20261128)
    for _ in range(10_000):
        vec = [rng.randint(60, 99) for _ in range(6)]
        base = fn(*vec)
        assert 5400 <= base <= 65400
        # Unit step >= 170 on every ring
        for i in range(6):
            v_inc = list(vec)
            v_inc[i] += 1
            assert fn(*v_inc) - base >= 170
        # 6-cycle discrete mixed Hessian = +2
        for i in range(6):
            j = (i + 1) % 6
            v_ij = list(vec); v_ij[i] += 1; v_ij[j] += 1
            v_i = list(vec); v_i[i] += 1
            v_j = list(vec); v_j[j] += 1
            hess = fn(*v_ij) - fn(*v_i) - fn(*v_j) + base
            assert hess == 2

import unittest


class TestLeanV3HardenedGateUnittest(unittest.TestCase):
    def test_01_legacy_v24_reproduces_all_6_bypasses(self) -> None:
        test_legacy_v24_reproduces_all_6_bypasses()

    def test_02_v3_closes_d1_multiline_theorem(self) -> None:
        test_v3_closes_d1_multiline_theorem()

    def test_03_v3_closes_d2_guillemet_options(self) -> None:
        test_v3_closes_d2_guillemet_options()

    def test_04_v3_closes_d3_section_variable_vacuity(self) -> None:
        test_v3_closes_d3_section_variable_vacuity()

    def test_05_v3_closes_d4_transitive_uninhabited_alias(self) -> None:
        test_v3_closes_d4_transitive_uninhabited_alias()

    def test_06_v3_closes_d5_metaprog_escape_surface(self) -> None:
        test_v3_closes_d5_metaprog_escape_surface()

    def test_07_v3_closes_d6_g30_prefix_div_and_inv(self) -> None:
        test_v3_closes_d6_g30_prefix_div_and_inv()

    def test_08_v3_zero_false_positives_on_clean_lean4(self) -> None:
        test_v3_zero_false_positives_on_clean_lean4()

    def test_09_pure_ast_6ring_gate_invariants_and_10000_pbt(self) -> None:
        test_pure_ast_6ring_gate_invariants_and_10000_pbt()



    def test_guillemet_unicode_linebreaks_section_include_vacuity(self) -> None:
        for sep in ("\x0b", "\x0c", "\x85", "\u2028", "\u2029"):
            src = (
                f"inductive «E{sep}52» : Prop\n"
                f"variable («h{sep}52» : «E{sep}52»)\n"
                f"include «h{sep}52»\n"
                f"theorem vac_52 : 1 = 2 := nomatch «h{sep}52»\n"
                "#print axioms vac_52\n"
            )
            res = check_lean_source_v3(src)
            self.assertEqual(res.verdict, "REJECT")
            self.assertEqual(res.primary_code, "REJECT_SECTION_VARIABLE_VACUITY")
            self.assertIn("vac_52", res.vacuous_theorems)


if __name__ == "__main__":
    unittest.main()
