-- SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
-- SPDX-License-Identifier: MIT
/-
Sf019Sf074PureInitZeroChoice.lean
STRAT-B87073E732 (2026-12-19): Constructive Zero-Classical.choice, Zero-Quot.sound Pure-Init Lean 4
Verification for sf-019 (twin sf-048) and sf-074 (twin sf-053).
Verified across 3 independent kernels via lean_cekirdek: lean --trust=0, leanchecker, and nanoda_bin.
Zero sorryAx, zero Classical.choice, zero Quot.sound, zero Lean.ofReduceBool.
-/

namespace StratB87073E732ZeroChoice

/-!
## Part 1: sf-019 (and faithful benchmark twin sf-048) — Zero-Choice Constructive Proofs
-/

def sf019Unfaithful (a : Int) : Prop :=
  a ^ 2 % 3 = 0 ∧ a ^ 2 % 3 = 1

def sf019Faithful (a : Int) : Prop :=
  a ^ 2 % 3 = 0 ∨ a ^ 2 % 3 = 1

theorem int_sq_eq_mul (a : Int) : a ^ 2 = a * a := by
  rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]

/-- Concrete small example a = 5 (verified by kernel rfl/reduction, zero axioms). -/
theorem sf019_witness_5_faithful : sf019Faithful 5 :=
  Or.inr rfl

/-- Concrete small example a = 5 refutes the defective ∧ statement (zero axioms). -/
theorem sf019_witness_5_refutes_unfaithful : ¬ sf019Unfaithful 5 := by
  intro h
  have h0 : (5 : Int) ^ 2 % 3 = 0 := h.1
  have h1 : (5 : Int) ^ 2 % 3 = 1 := rfl
  rw [h1] at h0
  contradiction

/-- Concrete small examples a = 0, 3, 5, -5 via kernel rfl (zero axioms). -/
theorem sf019_small_examples_rfl :
    sf019Faithful 0 ∧ sf019Faithful 3 ∧ sf019Faithful 5 ∧ sf019Faithful (-5) :=
  ⟨Or.inl rfl, Or.inl rfl, Or.inr rfl, Or.inr rfl⟩

/-- Universal constructive refutation of sf-019's defective ∧ statement (zero axioms). -/
theorem sf019_unfaithful_universally_false (a : Int) : ¬ sf019Unfaithful a := by
  intro h
  have h01 : (0 : Int) = 1 := Eq.trans h.1.symm h.2
  contradiction

theorem sf019_unfaithful_not_forall : ¬ (∀ a : Int, sf019Unfaithful a) := by
  intro h
  exact sf019_witness_5_refutes_unfaithful (h 5)

theorem nat_lt3_cases (m : Nat) (hm : m < 3) : m = 0 ∨ m = 1 ∨ m = 2 := by
  match m with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr rfl)
  | k + 3 => exact False.elim (Nat.not_lt_zero k (Nat.lt_of_add_lt_add_right hm))

theorem int_emod3_tri (a : Int) : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by
  have hnn : 0 ≤ a % 3 := Int.emod_nonneg a (by decide)
  have hlt : a % 3 < 3 := Int.emod_lt_of_pos a (by decide)
  have htoNat : ((a % 3).toNat : Int) = a % 3 := Int.toNat_of_nonneg hnn
  have hltNat : (a % 3).toNat < 3 := by
    have hlt' : ((a % 3).toNat : Int) < (3 : Nat) := by rw [htoNat]; exact hlt
    exact Int.ofNat_lt.mp hlt'
  rcases nat_lt3_cases (a % 3).toNat hltNat with h0 | h1 | h2
  · exact Or.inl (by rw [← htoNat, h0]; rfl)
  · exact Or.inr (Or.inl (by rw [← htoNat, h1]; rfl))
  · exact Or.inr (Or.inr (by rw [← htoNat, h2]; rfl))

/-- Universal constructive proof of repaired sf-019 / sf-048 (uses ONLY propext; 0 Classical.choice). -/
theorem sf019_faithful_all (a : Int) : a ^ 2 % 3 = 0 ∨ a ^ 2 % 3 = 1 := by
  rw [int_sq_eq_mul, Int.mul_emod]
  rcases int_emod3_tri a with h0 | h1 | h2
  · rw [h0]; exact Or.inl rfl
  · rw [h1]; exact Or.inr rfl
  · rw [h2]; exact Or.inr rfl

theorem sf019_faithful_dvd_or_rem1 (a : Int) : (3 ∣ a ^ 2) ∨ a ^ 2 % 3 = 1 := by
  rcases sf019_faithful_all a with h0 | h1
  · exact Or.inl (Int.dvd_of_emod_eq_zero h0)
  · exact Or.inr h1

/-!
## Part 2: sf-074 (and off-by-one twin sf-053) — Explicit Upper-Bound Equivalence & Zero-Choice Proofs
-/

def sumRange : Nat -> (Nat -> Nat) -> Nat
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

/-- Explicit 1-indexed closed interval sum ∑_{i=1}^{n} g(i) matching Finset.Icc 1 n / Finset.Ico 1 (n + 1). -/
def sumIcc1 : Nat -> (Nat -> Nat) -> Nat
  | 0, _ => 0
  | n + 1, g => sumIcc1 n g + g (n + 1)

/-- Half-open interval sum ∑_{i=1}^{n-1} g(i) matching defective Finset.Ico 1 n. -/
def sumIco1 (n : Nat) (g : Nat -> Nat) : Nat :=
  sumIcc1 (n - 1) g

theorem nat_sq_succ_identity (n : Nat) :
    (n * n + 2 * n) + 1 = (n + 1) * (n + 1) := by
  have h2 : 2 * n = n + n := Nat.two_mul n
  rw [h2, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_one, Nat.one_mul]
  ac_rfl

theorem nat_step_identity (m : Nat) :
    (m * m + 2 * m) + (2 * m + 3) = (m + 1) * (m + 1) + 2 * (m + 1) := by
  have h3 : (3 : Nat) = 1 + 2 := rfl
  rw [h3]
  have hmain : (m * m + 2 * m) + (2 * m + (1 + 2)) = ((m * m + 2 * m) + 1) + (2 * m + 2) := by
    ac_rfl
  rw [hmain, nat_sq_succ_identity m, Nat.mul_add 2 m 1, Nat.mul_one]

theorem sf074_nat_closed_form (n : Nat) :
    sumRange n (fun k => 2 * k + 3) = n * n + 2 * n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange, ih]
    exact nat_step_identity m

/-- Shift bijection: explicit 1-indexed sum ∑_{i=1}^n (2i+1) equals 0-indexed ∑_{k=0}^{n-1} (2k+3). -/
theorem sf074_shift_bijection_icc1_eq_range (n : Nat) :
    sumIcc1 n (fun i => 2 * i + 1) = sumRange n (fun k => 2 * k + 3) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumIcc1, sumRange, ih, Nat.mul_add, Nat.mul_one]

/-- Universal Int proof of primary sf-074 (uses ONLY propext; 0 Classical.choice, 0 Quot.sound). -/
theorem sf074_primary_faithful_int (n : Nat) :
    ((sumRange n (fun k => 2 * k + 3) : Nat) : Int) = ((n + 1 : Nat) : Int) ^ 2 - 1 := by
  rw [sf074_nat_closed_form, int_sq_eq_mul]
  have hmul : ((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int) = (((n + 1) * (n + 1) : Nat) : Int) :=
    (Int.natCast_mul (n + 1) (n + 1)).symm
  have hcast : (((n * n + 2 * n) + 1 : Nat) : Int) = ((n * n + 2 * n : Nat) : Int) + 1 :=
    Int.natCast_add (n * n + 2 * n) 1
  rw [hmul, ← nat_sq_succ_identity n, hcast, Int.add_sub_assoc]
  have h11 : (1 : Int) - 1 = 0 := rfl
  rw [h11, Int.add_zero]

/-- Universal Int proof of explicit upper-bound 1-indexed rewrite ∑_{i ∈ Icc 1 n} (2i + 1) = (n+1)^2 - 1. -/
theorem sf074_explicit_upper_bound_icc1_int (n : Nat) :
    ((sumIcc1 n (fun i => 2 * i + 1) : Nat) : Int) = ((n + 1 : Nat) : Int) ^ 2 - 1 := by
  rw [sf074_shift_bijection_icc1_eq_range]
  exact sf074_primary_faithful_int n

/-- Exact closed form for off-by-one twin sf-053 (Finset.range (n + 1) with 2*k+3): equals (n+2)^2 - 1. -/
theorem sf053_offbyone_exact_value (n : Nat) :
    ((sumRange (n + 1) (fun k => 2 * k + 3) : Nat) : Int) = ((n + 2 : Nat) : Int) ^ 2 - 1 :=
  sf074_primary_faithful_int (n + 1)

/-- Universal zero-choice refutation of off-by-one twin sf-053 for EVERY n : Nat. -/
theorem sf053_offbyone_universally_false (n : Nat) :
    ((sumRange (n + 1) (fun k => 2 * k + 3) : Nat) : Int) ≠ ((n + 1 : Nat) : Int) ^ 2 - 1 := by
  intro h
  rw [← sf074_primary_faithful_int n] at h
  simp only [sumRange, sf074_nat_closed_form] at h
  have heq : (n * n + 2 * n) + (2 * n + 3) = n * n + 2 * n := Int.ofNat.inj h
  have hinj : (n * n + 2 * n) + (2 * n + 3) = (n * n + 2 * n) + 0 := by
    rw [Nat.add_zero]; exact heq
  have hzero : 2 * n + 3 = 0 := Nat.add_left_cancel hinj
  exact Nat.succ_ne_zero (2 * n + 2) hzero

/-- Unshifted summand 2*k+1 on range n gives n^2, failing for every n >= 1. -/
theorem sf074_unshifted_2k_plus_1_closed (n : Nat) :
    sumRange n (fun k => 2 * k + 1) = n * n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange, ih]
    have h2 : 2 * m = m + m := Nat.two_mul m
    rw [h2, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    ac_rfl

theorem sf074_unshifted_false_for_succ (m : Nat) :
    sumRange (m + 1) (fun k => 2 * k + 1) ≠ (m + 1) * (m + 1) + 2 * (m + 1) := by
  rw [sf074_unshifted_2k_plus_1_closed]
  intro h
  have h0 : (m + 1) * (m + 1) + 0 = (m + 1) * (m + 1) + 2 * (m + 1) := by
    rw [Nat.add_zero]; exact h
  have hbad : 0 = 2 * (m + 1) := Nat.add_left_cancel h0
  rw [Nat.mul_add, Nat.mul_one] at hbad
  exact Nat.succ_ne_zero (2 * m + 1) hbad.symm

/-- Half-open Ico 1 n with 2*i+1 misses the n-th term 2n+1 (witness n = 1: 0 != 3 via decide). -/
theorem sf074_ico1_n_offbyone_witness_1 :
    sumIco1 1 (fun i => 2 * i + 1) ≠ 1 * 1 + 2 * 1 := by
  decide

/-- Small numeric checks for n = 0, 1, 2, 3, 5 via explicit kernel decide (0, 3, 8, 15, 35). -/
theorem sf074_small_values_decide :
    sumIcc1 0 (fun i => 2 * i + 1) = 0 ∧
    sumIcc1 1 (fun i => 2 * i + 1) = 3 ∧
    sumIcc1 2 (fun i => 2 * i + 1) = 8 ∧
    sumIcc1 3 (fun i => 2 * i + 1) = 15 ∧
    sumIcc1 5 (fun i => 2 * i + 1) = 35 := by
  decide

#print axioms sf019_witness_5_faithful
#print axioms sf019_witness_5_refutes_unfaithful
#print axioms sf019_unfaithful_universally_false
#print axioms sf019_faithful_all
#print axioms sf019_faithful_dvd_or_rem1
#print axioms sf074_nat_closed_form
#print axioms sf074_shift_bijection_icc1_eq_range
#print axioms sf074_primary_faithful_int
#print axioms sf074_explicit_upper_bound_icc1_int
#print axioms sf053_offbyone_exact_value
#print axioms sf053_offbyone_universally_false
#print axioms sf074_unshifted_false_for_succ
#print axioms sf074_ico1_n_offbyone_witness_1
#print axioms sf074_small_values_decide

end StratB87073E732ZeroChoice
