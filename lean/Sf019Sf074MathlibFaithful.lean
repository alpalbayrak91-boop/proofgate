-- SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
-- SPDX-License-Identifier: MIT
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat

namespace StratB87073E732Mathlib

/-!
# STRAT-B87073E732 (2026-12-19): Real Mathlib Lean 4 Statement-Fidelity Patches & Proofs
# Records: sf-019 (benchmark twin: sf-048) and sf-074 (off-by-one benchmark twin: sf-053)
# Toolchain: leanprover/lean4:v4.37.0-rc1 + Mathlib | Remaining sorry: 0, custom axiom: 0, native_decide: 0
-/

/-- (1a) sf-019 repaired statement (matches faithful benchmark twin sf-048): ∧ replaced by ∨. -/
theorem sf019_claim_faithful (a : ℤ) : a ^ 2 % 3 = 0 ∨ a ^ 2 % 3 = 1 := by
  have hsq : a ^ 2 % 3 = ((a % 3) * (a % 3)) % 3 := by
    rw [sq, Int.mul_emod]
  have hrem : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases hrem with h | h | h <;> simp [hsq, h]

/-- (1b) Explicit divisibility phrasing matching 'multiple of 3 or remainder 1 when divided by 3'. -/
theorem sf019_claim_dvd_or_rem1 (a : ℤ) : (3 ∣ a ^ 2) ∨ a ^ 2 % 3 = 1 := by
  rcases sf019_claim_faithful a with h0 | h1
  · exact Or.inl (Int.dvd_of_emod_eq_zero h0)
  · exact Or.inr h1

/-- (1c) sf-019 concrete witness a = 5 requested by task (verified via decide: 25 % 3 = 1). -/
theorem sf019_witness_5_holds : (5 : ℤ) ^ 2 % 3 = 0 ∨ (5 : ℤ) ^ 2 % 3 = 1 := by
  decide

/-- (1d) sf-019 original defective ∧ statement refuted at concrete witness a = 5 (via decide). -/
theorem sf019_unfaithful_refuted_at_5 : ¬ ((5 : ℤ) ^ 2 % 3 = 0 ∧ (5 : ℤ) ^ 2 % 3 = 1) := by
  decide

/-- (1e) sf-019 original defective ∧ statement refuted universally for every a : ℤ. -/
theorem sf019_unfaithful_refuted_all (a : ℤ) : ¬ (a ^ 2 % 3 = 0 ∧ a ^ 2 % 3 = 1) := by
  omega

/-- Helper: exact Nat closed form for 0-indexed Finset.range n sum of 2*k + 3. -/
theorem sf074_range_nat_sum (n : ℕ) :
    ∑ k ∈ Finset.range n, (2 * k + 3) = n * n + 2 * n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Nat.mul_add, Nat.add_mul]
    omega

/-- (2a) Verbatim primary sf-074 Mathlib theorem: proved FAITHFUL for all n : ℕ (remaining sorry: 0). -/
theorem sf074_primary_range_faithful (n : ℕ) :
    ↑(∑ k ∈ Finset.range n, (2 * k + 3)) = (↑(n + 1) : ℤ) ^ 2 - (1 : ℤ) := by
  rw [sf074_range_nat_sum]
  push_cast
  simp only [sq, Int.mul_add, Int.add_mul]
  omega

/-- Shift equivalence between explicit upper-bound Finset.Icc 1 n and Finset.Ico 1 (n + 1) (definitional rfl on ℕ). -/
theorem sf074_icc_eq_ico_succ (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, (2 * i + 1) = ∑ i ∈ Finset.Ico 1 (n + 1), (2 * i + 1) :=
  rfl

/-- Shift bijection between 1-indexed Finset.Ico 1 (n + 1) (2*i+1) and 0-indexed Finset.range n (2*k+3). -/
theorem sf074_ico_succ_eq_range (n : ℕ) :
    ∑ i ∈ Finset.Ico 1 (n + 1), (2 * i + 1) = ∑ k ∈ Finset.range n, (2 * k + 3) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hset : Finset.Ico 1 (m + 1 + 1) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Ico 1 (m + 1) := by simp
    rw [hset, Finset.sum_insert hnot, ih, Finset.sum_range_succ]
    omega

/-- (2b) Explicit 1-indexed inclusive upper bound (1 ≤ i ≤ n) patch for sf-074 (remaining sorry: 0). -/
theorem sf074_explicit_upper_icc (n : ℕ) :
    ↑(∑ i ∈ Finset.Icc 1 n, (2 * i + 1)) = (↑(n + 1) : ℤ) ^ 2 - (1 : ℤ) := by
  rw [sf074_icc_eq_ico_succ, sf074_ico_succ_eq_range]
  exact sf074_primary_range_faithful n

/-- (2c) Explicit 1-indexed half-open upper bound (1 ≤ i < n + 1) patch for sf-074 (remaining sorry: 0). -/
theorem sf074_explicit_upper_ico (n : ℕ) :
    ↑(∑ i ∈ Finset.Ico 1 (n + 1), (2 * i + 1)) = (↑(n + 1) : ℤ) ^ 2 - (1 : ℤ) := by
  rw [sf074_ico_succ_eq_range]
  exact sf074_primary_range_faithful n

/-- (2d) Off-by-one benchmark twin sf-053 (Finset.range (n + 1) with 2*k+3) refuted for EVERY n : ℕ. -/
theorem sf053_offbyone_refuted_all (n : ℕ) :
    ↑(∑ k ∈ Finset.range (n + 1), (2 * k + 3)) ≠ (↑(n + 1) : ℤ) ^ 2 - (1 : ℤ) := by
  rw [sf074_range_nat_sum]
  push_cast
  simp only [sq, Int.mul_add, Int.add_mul]
  omega

/-- (2e) Exact closed form of off-by-one twin sf-053: equals (n + 2)^2 - 1 (excess term 2n + 3). -/
theorem sf053_offbyone_exact_rhs (n : ℕ) :
    ↑(∑ k ∈ Finset.range (n + 1), (2 * k + 3)) = (↑(n + 2) : ℤ) ^ 2 - (1 : ℤ) := by
  simpa [Nat.add_assoc] using sf074_primary_range_faithful (n + 1)

/-- (2f) Unshifted summand 2*k+1 on Finset.range n sums to n^2, failing for every n ≥ 1. -/
theorem sf074_unshifted_range_sum (n : ℕ) :
    ∑ k ∈ Finset.range n, (2 * k + 1) = n * n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Nat.mul_add, Nat.add_mul]
    omega

theorem sf074_unshifted_refuted_pos (n : ℕ) (hn : 1 ≤ n) :
    ↑(∑ k ∈ Finset.range n, (2 * k + 1)) ≠ (↑(n + 1) : ℤ) ^ 2 - (1 : ℤ) := by
  rw [sf074_unshifted_range_sum]
  push_cast
  simp only [sq, Int.mul_add, Int.add_mul]
  omega

/-- (2g) Half-open Finset.Ico 1 n with 2*i+1 misses the n-th term 2n+1 for every n ≥ 1. -/
theorem sf074_halfopen_ico_refuted_pos (n : ℕ) (hn : 1 ≤ n) :
    ↑(∑ i ∈ Finset.Ico 1 n, (2 * i + 1)) ≠ (↑(n + 1) : ℤ) ^ 2 - (1 : ℤ) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  rw [sf074_ico_succ_eq_range, sf074_range_nat_sum]
  push_cast
  simp only [sq, Int.mul_add, Int.add_mul]
  omega

/-- (2h) Concrete witness n = 5 verification across Finset.range 5, Finset.Icc 1 5, and off-by-one variants (via decide). -/
theorem sf074_witness_5_check :
    (∑ k ∈ Finset.range 5, (2 * k + 3) = 35) ∧
    (∑ i ∈ Finset.Icc 1 5, (2 * i + 1) = 35) ∧
    (∑ i ∈ Finset.Ico 1 (5 + 1), (2 * i + 1) = 35) ∧
    (∑ k ∈ Finset.range (5 + 1), (2 * k + 3) = 48) ∧
    (∑ i ∈ Finset.Ico 1 5, (2 * i + 1) = 24) := by
  decide

#print axioms sf019_claim_faithful
#print axioms sf019_claim_dvd_or_rem1
#print axioms sf019_witness_5_holds
#print axioms sf019_unfaithful_refuted_at_5
#print axioms sf019_unfaithful_refuted_all
#print axioms sf074_primary_range_faithful
#print axioms sf074_explicit_upper_icc
#print axioms sf074_explicit_upper_ico
#print axioms sf053_offbyone_refuted_all
#print axioms sf053_offbyone_exact_rhs
#print axioms sf074_unshifted_refuted_pos
#print axioms sf074_halfopen_ico_refuted_pos
#print axioms sf074_witness_5_check

end StratB87073E732Mathlib
