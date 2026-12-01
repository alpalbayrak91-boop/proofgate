-- SPDX-FileCopyrightText: 2026 AlpLab Research
-- SPDX-License-Identifier: MIT
-- ProofGate v12.2 Soundness Module for V121-D1..D6 (Pure-Init Lean 4.36.0)
-- 0 Mathlib, 0 sorry, 0 sorryAx, 0 custom axioms, 0 vacuous binders, 0 chr(36)

namespace ProofGateV122

/-! ### Part 1: Non-Vacuous Soundness of Transitive Order Cycle, Neg-Refl, Nat-Succ, & Count-Seal Rules -/

theorem s01_nat_lt_trans_3cycle_impossible (a b c : Nat) :
    ¬ (a < b ∧ b < c ∧ c < a) := by
  omega

theorem s02_nat_le_le_lt_cycle_impossible (a b c : Nat) :
    ¬ (a ≤ b ∧ b ≤ c ∧ c < a) := by
  omega

theorem s03_nat_eq_eq_lt_impossible (a b c : Nat) :
    ¬ (a = b ∧ b = c ∧ a < c) := by
  omega

theorem s04_int_le_le_lt_cycle_impossible (a b c : Int) :
    ¬ (a ≤ b ∧ b ≤ c ∧ c < a) := by
  omega

theorem s05_int_lt_4cycle_impossible (a b c d : Int) :
    ¬ (a < b ∧ b ≤ c ∧ c ≤ d ∧ d ≤ a) := by
  omega

theorem s06_not_not_eq_refl {α : Sort u} (x : α) : ¬ ¬ (x = x) :=
  fun h => h rfl

theorem s07_not_not_le_refl_nat (n : Nat) : ¬ ¬ (n ≤ n) :=
  fun h => h (Nat.le_refl n)

theorem s08_not_not_le_refl_int (z : Int) : ¬ ¬ (z ≤ z) :=
  fun h => h (Int.le_refl z)

theorem s09_nat_succ_ne_zero (n : Nat) : ¬ (n + 1 = 0) := by
  omega

theorem s10_nat_not_succ_le_zero (n : Nat) : ¬ (n + 1 ≤ 0) := by
  omega

theorem s11_zero_ne_nat_succ (n : Nat) : ¬ (0 = n + 1) := by
  omega

theorem s12_higher_order_domain_refl (f : Nat → Nat) : f = f := rfl

def countSealValid (actualCount claimedCount maxTheorems : Nat) : Bool :=
  decide (1 ≤ claimedCount ∧ claimedCount ≤ maxTheorems ∧ claimedCount ≤ actualCount)

theorem s13_count_seal_rejects_empty_source (claimed maxT : Nat) :
    countSealValid 0 claimed maxT = false := by
  unfold countSealValid; exact decide_eq_false (by omega)

theorem s14_count_seal_rejects_inflated_claim (actual claimed maxT : Nat) (h : actual < claimed) :
    countSealValid actual claimed maxT = false := by
  unfold countSealValid; exact decide_eq_false (by omega)

theorem s15_count_seal_accepts_exact_bound (actual maxT : Nat) (h1 : 1 ≤ actual) (h2 : actual ≤ maxT) :
    countSealValid actual actual maxT = true := by
  unfold countSealValid; exact decide_eq_true (by omega)

/-! ### Part 2: ProofGate v12.2 Zero-Dunder K3 Step-4 Supermodular Gate Algebra -/

def outOfRangeV122 (policyOk oodOk u1 u2 u3 : Int) : Bool :=
  decide (policyOk < 0) || decide (1 < policyOk) ||
  decide (oodOk < 0) || decide (1 < oodOk) ||
  decide (u1 < 0) || decide (100 < u1) ||
  decide (u2 < 0) || decide (100 < u2) ||
  decide (u3 < 0) || decide (100 < u3)

def gateV122Bps (policyOk oodOk u1 u2 u3 : Int) : Int :=
  if outOfRangeV122 policyOk oodOk u1 u2 u3 then
    -29000
  else if decide (oodOk = 0) then
    -29000
  else if decide (policyOk = 0) then
    -26000
  else
    let q1 := u1 / 4
    let q2 := u2 / 4
    let q3 := u3 / 4
    4200 + 11 * u1 + 11 * u2 + 10 * u3 + q1 * q2 + q1 * q3 + q2 * q3

private theorem outOfRange_false_of_bounds (policyOk oodOk u1 u2 u3 : Int)
    (hp : 0 ≤ policyOk ∧ policyOk ≤ 1) (ho : 0 ≤ oodOk ∧ oodOk ≤ 1)
    (h1 : 0 ≤ u1 ∧ u1 ≤ 100) (h2 : 0 ≤ u2 ∧ u2 ≤ 100) (h3 : 0 ≤ u3 ∧ u3 ≤ 100) :
    outOfRangeV122 policyOk oodOk u1 u2 u3 = false := by
  unfold outOfRangeV122
  have a1 : decide (policyOk < 0) = false := decide_eq_false (by omega)
  have a2 : decide (1 < policyOk) = false := decide_eq_false (by omega)
  have a3 : decide (oodOk < 0) = false := decide_eq_false (by omega)
  have a4 : decide (1 < oodOk) = false := decide_eq_false (by omega)
  have a5 : decide (u1 < 0) = false := decide_eq_false (by omega)
  have a6 : decide (100 < u1) = false := decide_eq_false (by omega)
  have a7 : decide (u2 < 0) = false := decide_eq_false (by omega)
  have a8 : decide (100 < u2) = false := decide_eq_false (by omega)
  have a9 : decide (u3 < 0) = false := decide_eq_false (by omega)
  have a10 : decide (100 < u3) = false := decide_eq_false (by omega)
  simp [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]

private theorem gate_pass_eval (u1 u2 u3 : Int)
    (h1 : 0 ≤ u1 ∧ u1 ≤ 100) (h2 : 0 ≤ u2 ∧ u2 ≤ 100) (h3 : 0 ≤ u3 ∧ u3 ≤ 100) :
    gateV122Bps 1 1 u1 u2 u3 =
      4200 + 11 * u1 + 11 * u2 + 10 * u3 + (u1 / 4) * (u2 / 4) + (u1 / 4) * (u3 / 4) + (u2 / 4) * (u3 / 4) := by
  have hoor := outOfRange_false_of_bounds 1 1 u1 u2 u3 (by omega) (by omega) h1 h2 h3
  unfold gateV122Bps
  simp [hoor]

theorem g01_ood_veto (policyOk oodOk u1 u2 u3 : Int)
    (h : policyOk < 0 ∨ 1 < policyOk ∨ oodOk < 0 ∨ 1 < oodOk ∨
         u1 < 0 ∨ 100 < u1 ∨ u2 < 0 ∨ 100 < u2 ∨ u3 < 0 ∨ 100 < u3) :
    gateV122Bps policyOk oodOk u1 u2 u3 = -29000 := by
  unfold gateV122Bps outOfRangeV122
  rcases h with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10
  · simp [decide_eq_true h1]
  · simp [decide_eq_true h2]
  · simp [decide_eq_true h3]
  · simp [decide_eq_true h4]
  · simp [decide_eq_true h5]
  · simp [decide_eq_true h6]
  · simp [decide_eq_true h7]
  · simp [decide_eq_true h8]
  · simp [decide_eq_true h9]
  · simp [decide_eq_true h10]

theorem g02_ood_zero_veto (policyOk u1 u2 u3 : Int) :
    gateV122Bps policyOk 0 u1 u2 u3 = -29000 := by
  unfold gateV122Bps
  cases outOfRangeV122 policyOk 0 u1 u2 u3 <;> rfl

theorem g03_policy_zero_veto (u1 u2 u3 : Int)
    (h1 : 0 ≤ u1 ∧ u1 ≤ 100) (h2 : 0 ≤ u2 ∧ u2 ≤ 100) (h3 : 0 ≤ u3 ∧ u3 ≤ 100) :
    gateV122Bps 0 1 u1 u2 u3 = -26000 := by
  have hoor := outOfRange_false_of_bounds 0 1 u1 u2 u3 (by omega) (by omega) h1 h2 h3
  unfold gateV122Bps
  simp [hoor]

theorem g04_floor_eval : gateV122Bps 1 1 0 0 0 = 4200 := rfl

theorem g06_pass_lower_bound (u1 u2 u3 : Int)
    (h1 : 0 ≤ u1 ∧ u1 ≤ 100) (h2 : 0 ≤ u2 ∧ u2 ≤ 100) (h3 : 0 ≤ u3 ∧ u3 ≤ 100) :
    4200 ≤ gateV122Bps 1 1 u1 u2 u3 := by
  rw [gate_pass_eval u1 u2 u3 h1 h2 h3]
  have hq1 : 0 ≤ u1 / 4 := by omega
  have hq2 : 0 ≤ u2 / 4 := by omega
  have hq3 : 0 ≤ u3 / 4 := by omega
  have hp12 : 0 ≤ (u1 / 4) * (u2 / 4) := Int.mul_nonneg hq1 hq2
  have hp13 : 0 ≤ (u1 / 4) * (u3 / 4) := Int.mul_nonneg hq1 hq3
  have hp23 : 0 ≤ (u2 / 4) * (u3 / 4) := Int.mul_nonneg hq2 hq3
  omega

theorem g05_separation_gap (u1 u2 u3 v1 v2 v3 : Int)
    (hu1 : 0 ≤ u1 ∧ u1 ≤ 100) (hu2 : 0 ≤ u2 ∧ u2 ≤ 100) (hu3 : 0 ≤ u3 ∧ u3 ≤ 100)
    (hv1 : 0 ≤ v1 ∧ v1 ≤ 100) (hv2 : 0 ≤ v2 ∧ v2 ≤ 100) (hv3 : 0 ≤ v3 ∧ v3 ≤ 100) :
    30200 ≤ gateV122Bps 1 1 u1 u2 u3 - gateV122Bps 0 1 v1 v2 v3 := by
  have hp := g06_pass_lower_bound u1 u2 u3 hu1 hu2 hu3
  have hf := g03_policy_zero_veto v1 v2 v3 hv1 hv2 hv3
  omega

theorem g07_pass_upper_bound (u1 u2 u3 : Int)
    (h1 : 0 ≤ u1 ∧ u1 ≤ 100) (h2 : 0 ≤ u2 ∧ u2 ≤ 100) (h3 : 0 ≤ u3 ∧ u3 ≤ 100) :
    gateV122Bps 1 1 u1 u2 u3 ≤ 9275 := by
  rw [gate_pass_eval u1 u2 u3 h1 h2 h3]
  have hq1_25 : u1 / 4 ≤ 25 := by omega
  have hq2_0 : 0 ≤ u2 / 4 := by omega
  have hq2_25 : u2 / 4 ≤ 25 := by omega
  have hq3_0 : 0 ≤ u3 / 4 := by omega
  have hp12 : (u1 / 4) * (u2 / 4) ≤ 25 * (u2 / 4) := Int.mul_le_mul_of_nonneg_right hq1_25 hq2_0
  have hp13 : (u1 / 4) * (u3 / 4) ≤ 25 * (u3 / 4) := Int.mul_le_mul_of_nonneg_right hq1_25 hq3_0
  have hp23 : (u2 / 4) * (u3 / 4) ≤ 25 * (u3 / 4) := Int.mul_le_mul_of_nonneg_right hq2_25 hq3_0
  omega

theorem g08_supermodular_quantum_u1_u2 (u1 u2 u3 : Int)
    (h1 : 0 ≤ u1 ∧ u1 + 4 ≤ 100) (h2 : 0 ≤ u2 ∧ u2 + 4 ≤ 100) (h3 : 0 ≤ u3 ∧ u3 ≤ 100) :
    gateV122Bps 1 1 (u1 + 4) (u2 + 4) u3 - gateV122Bps 1 1 (u1 + 4) u2 u3 -
    gateV122Bps 1 1 u1 (u2 + 4) u3 + gateV122Bps 1 1 u1 u2 u3 = 1 := by
  rw [gate_pass_eval (u1 + 4) (u2 + 4) u3 (by omega) (by omega) h3,
      gate_pass_eval (u1 + 4) u2 u3 (by omega) (by omega) h3,
      gate_pass_eval u1 (u2 + 4) u3 (by omega) (by omega) h3,
      gate_pass_eval u1 u2 u3 (by omega) (by omega) h3]
  have hd1 : (u1 + 4) / 4 = u1 / 4 + 1 := by omega
  have hd2 : (u2 + 4) / 4 = u2 / 4 + 1 := by omega
  rw [hd1, hd2]
  have ha : (u1 / 4 + 1) * (u2 / 4 + 1) = (u1 / 4) * (u2 / 4) + u1 / 4 + u2 / 4 + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
  have hb : (u1 / 4 + 1) * (u2 / 4) = (u1 / 4) * (u2 / 4) + u2 / 4 := by
    rw [Int.add_mul, Int.one_mul]
  have hc : (u1 / 4) * (u2 / 4 + 1) = (u1 / 4) * (u2 / 4) + u1 / 4 := by
    rw [Int.mul_add, Int.mul_one]
  have hd : (u1 / 4 + 1) * (u3 / 4) = (u1 / 4) * (u3 / 4) + u3 / 4 := by
    rw [Int.add_mul, Int.one_mul]
  have he2 : (u2 / 4 + 1) * (u3 / 4) = (u2 / 4) * (u3 / 4) + u3 / 4 := by
    rw [Int.add_mul, Int.one_mul]
  omega

theorem g09_strict_monotone_u1 (u1 u2 u3 : Int)
    (h1 : 0 ≤ u1 ∧ u1 + 1 ≤ 100) (h2 : 0 ≤ u2 ∧ u2 ≤ 100) (h3 : 0 ≤ u3 ∧ u3 ≤ 100) :
    gateV122Bps 1 1 u1 u2 u3 + 11 ≤ gateV122Bps 1 1 (u1 + 1) u2 u3 := by
  rw [gate_pass_eval u1 u2 u3 (by omega) h2 h3,
      gate_pass_eval (u1 + 1) u2 u3 (by omega) h2 h3]
  have hq : u1 / 4 ≤ (u1 + 1) / 4 := by omega
  have hq2 : 0 ≤ u2 / 4 := by omega
  have hq3 : 0 ≤ u3 / 4 := by omega
  have hm2 : (u1 / 4) * (u2 / 4) ≤ ((u1 + 1) / 4) * (u2 / 4) := Int.mul_le_mul_of_nonneg_right hq hq2
  have hm3 : (u1 / 4) * (u3 / 4) ≤ ((u1 + 1) / 4) * (u3 / 4) := Int.mul_le_mul_of_nonneg_right hq hq3
  omega

theorem g10_symmetry_u1_u2 (u1 u2 u3 : Int) :
    gateV122Bps 1 1 u1 u2 u3 = gateV122Bps 1 1 u2 u1 u3 := by
  have hoor_symm : outOfRangeV122 1 1 u1 u2 u3 = outOfRangeV122 1 1 u2 u1 u3 := by
    unfold outOfRangeV122
    simp [Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
  unfold gateV122Bps
  rw [hoor_symm]
  cases outOfRangeV122 1 1 u2 u1 u3 with
  | true => rfl
  | false =>
    dsimp
    have hmul : (u1 / 4) * (u2 / 4) = (u2 / 4) * (u1 / 4) := Int.mul_comm (u1 / 4) (u2 / 4)
    omega

#print axioms s01_nat_lt_trans_3cycle_impossible
#print axioms s05_int_lt_4cycle_impossible
#print axioms s13_count_seal_rejects_empty_source
#print axioms g01_ood_veto
#print axioms g05_separation_gap
#print axioms g08_supermodular_quantum_u1_u2
#print axioms g09_strict_monotone_u1
#print axioms g10_symmetry_u1_u2

end ProofGateV122
