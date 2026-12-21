-- SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
-- SPDX-License-Identifier: MIT
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace StratFB9A5D75CC

/-!
# STRAT-FB9A5D75CC (2026-12-21): Lean 4 Statement-Fidelity Referee & Repair
# Records: sf-039 (inequality strictness <= vs <) and sf-053 (Finset.range (n+1) off-by-one)
# Notice: sf-061 is intentionally untouched per task constraint.
-/

-- ============================================================================
-- Part 1: sf-039 (Real inequality: <= vs strict <)
-- Natural language: For real numbers a and c, prove 2 * a * (2 + c) <= a^2 + c^2 + 4 * (1 + c).
-- Defective Lean 4: theorem claim (a c : ℝ) : 2 * a * (2 + c) < a ^ 2 + c ^ 2 + 4 * (1 + c)
-- ============================================================================

/-- Exact algebraic difference: RHS - LHS = (a - c - 2)^2. -/
theorem sf039_algebraic_identity (a c : ℝ) :
    a ^ 2 + c ^ 2 + 4 * (1 + c) - 2 * a * (2 + c) = (a - c - 2) ^ 2 := by
  ring

/-- Repaired faithful statement for sf-039: non-strict <= holds for all a, c : ℝ. -/
theorem sf039_claim_faithful (a c : ℝ) :
    2 * a * (2 + c) ≤ a ^ 2 + c ^ 2 + 4 * (1 + c) := by
  have hsq : 0 ≤ (a - c - 2) ^ 2 := sq_nonneg (a - c - 2)
  have hid := sf039_algebraic_identity a c
  linarith

/-- Equality holds iff a = c + 2 (entire affine line of counterexamples to strict <). -/
theorem sf039_equality_locus_iff (a c : ℝ) :
    2 * a * (2 + c) = a ^ 2 + c ^ 2 + 4 * (1 + c) ↔ a = c + 2 := by
  constructor
  · intro heq
    have h0 : (a - c - 2) ^ 2 = 0 := by
      have hid := sf039_algebraic_identity a c
      linarith
    have hlin : a - c - 2 = 0 := sq_eq_zero_iff.mp h0
    linarith
  · intro h
    subst h
    ring

/-- Concrete witness (a, c) = (2, 0): LHS = 8, RHS = 8, refuting strict <. -/
theorem sf039_unfaithful_refuted_at_2_0 :
    ¬ (2 * (2 : ℝ) * (2 + 0) < (2 : ℝ) ^ 2 + 0 ^ 2 + 4 * (1 + 0)) := by
  norm_num

/-- Concrete witness (a, c) = (0, -2): LHS = 0, RHS = 0, refuting strict <. -/
theorem sf039_unfaithful_refuted_at_0_neg2 :
    ¬ (2 * (0 : ℝ) * (2 + (-2)) < (0 : ℝ) ^ 2 + (-2 : ℝ) ^ 2 + 4 * (1 + (-2))) := by
  norm_num

/-- Concrete witness (a, c) = (3, 1): LHS = 18, RHS = 18, refuting strict <. -/
theorem sf039_unfaithful_refuted_at_3_1 :
    ¬ (2 * (3 : ℝ) * (2 + 1) < (3 : ℝ) ^ 2 + (1 : ℝ) ^ 2 + 4 * (1 + 1)) := by
  norm_num

/-- Universal refutation along the entire equality line (a, c) = (t + 2, t). -/
theorem sf039_unfaithful_refuted_on_line (t : ℝ) :
    ¬ (2 * (t + 2) * (2 + t) < (t + 2) ^ 2 + t ^ 2 + 4 * (1 + t)) := by
  have heq : 2 * (t + 2) * (2 + t) = (t + 2) ^ 2 + t ^ 2 + 4 * (1 + t) := by ring
  linarith

/-- The original sf-039 universal Lean 4 claim is mathematically FALSE. -/
theorem sf039_unfaithful_claim_false :
    ¬ (∀ a c : ℝ, 2 * a * (2 + c) < a ^ 2 + c ^ 2 + 4 * (1 + c)) := by
  intro hall
  exact sf039_unfaithful_refuted_at_2_0 (hall 2 0)

-- ============================================================================
-- Part 2: sf-053 (Arithmetic series sum: Finset.range (n+1) off-by-one)
-- Natural language: Show that the sum of the first n terms of the sequence
--   3, 5, 7, 9, ... is (n + 1)^2 - 1.
-- Defective Lean 4: theorem claim (n : ℕ) :
--   ↑(∑ k ∈ Finset.range (n + 1), (2 * k + 3)) = ↑(n + 1) ^ 2 - (1 : ℤ)
-- ============================================================================

/-- Term count of faithful 0-indexed domain Finset.range n is n. -/
theorem sf053_card_faithful (n : ℕ) : (Finset.range n).card = n :=
  Finset.card_range n

/-- Term count of defective domain Finset.range (n + 1) is n + 1 (off-by-one). -/
theorem sf053_card_buggy (n : ℕ) : (Finset.range (n + 1)).card = n + 1 :=
  Finset.card_range (n + 1)

/-- Closed form over ℕ for the first n terms (k = 0 .. n-1). -/
theorem sf053_range_nat_sum (n : ℕ) :
    ∑ k ∈ Finset.range n, (2 * k + 3) = n * n + 2 * n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Repaired faithful 0-indexed statement for sf-053 (matches faithful twin sf-074). -/
theorem sf053_claim_faithful (n : ℕ) :
    ↑(∑ k ∈ Finset.range n, (2 * k + 3)) = (↑(n + 1) : ℤ) ^ 2 - (1 : ℤ) := by
  rw [sf053_range_nat_sum]
  push_cast
  ring

/-- Index shift bijection between 1-indexed Finset.Icc 1 n (2*i+1) and 0-indexed Finset.range n (2*k+3). -/
theorem sf053_icc_eq_range (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, (2 * i + 1) = ∑ k ∈ Finset.range n, (2 * k + 3) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hset : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hset, Finset.sum_insert hnot, ih, Finset.sum_range_succ]
    omega

/-- Repaired faithful 1-indexed explicit-bound statement for sf-053. -/
theorem sf053_claim_faithful_icc (n : ℕ) :
    ↑(∑ i ∈ Finset.Icc 1 n, (2 * i + 1)) = (↑(n + 1) : ℤ) ^ 2 - (1 : ℤ) := by
  rw [sf053_icc_eq_range]
  exact sf053_claim_faithful n

/-- Exact algebraic excess of defective sf-053 over RHS is 2*n + 3 > 0 for every n : ℕ. -/
theorem sf053_buggy_excess (n : ℕ) :
    (↑(∑ k ∈ Finset.range (n + 1), (2 * k + 3)) : ℤ) - ((↑(n + 1) : ℤ) ^ 2 - (1 : ℤ)) =
      2 * (n : ℤ) + 3 := by
  rw [sf053_range_nat_sum]
  push_cast
  ring

/-- Exact closed form of defective sf-053 is (n + 2)^2 - 1. -/
theorem sf053_buggy_exact_rhs (n : ℕ) :
    ↑(∑ k ∈ Finset.range (n + 1), (2 * k + 3)) = (↑(n + 2) : ℤ) ^ 2 - (1 : ℤ) := by
  rw [sf053_range_nat_sum]
  push_cast
  ring

/-- Defective sf-053 statement is FALSE for EVERY n : ℕ (never equals RHS). -/
theorem sf053_unfaithful_refuted_all (n : ℕ) :
    ↑(∑ k ∈ Finset.range (n + 1), (2 * k + 3)) ≠ (↑(n + 1) : ℤ) ^ 2 - (1 : ℤ) := by
  have hex := sf053_buggy_excess n
  omega

/-- Concrete small-n numerical check (verified via decide for n in {0, 1, 2, 3, 5}). -/
theorem sf053_concrete_small_values_decide :
    (∑ k ∈ Finset.range 0, (2 * k + 3) = 0) ∧
    (∑ k ∈ Finset.range 1, (2 * k + 3) = 3) ∧
    (∑ k ∈ Finset.range 2, (2 * k + 3) = 8) ∧
    (∑ k ∈ Finset.range 3, (2 * k + 3) = 15) ∧
    (∑ k ∈ Finset.range 4, (2 * k + 3) = 24) ∧
    (∑ k ∈ Finset.range 5, (2 * k + 3) = 35) ∧
    (∑ k ∈ Finset.range 6, (2 * k + 3) = 48) := by
  decide

#print axioms sf039_claim_faithful
#print axioms sf039_equality_locus_iff
#print axioms sf039_unfaithful_claim_false
#print axioms sf053_claim_faithful
#print axioms sf053_claim_faithful_icc
#print axioms sf053_buggy_excess
#print axioms sf053_unfaithful_refuted_all
#print axioms sf053_concrete_small_values_decide

end StratFB9A5D75CC
