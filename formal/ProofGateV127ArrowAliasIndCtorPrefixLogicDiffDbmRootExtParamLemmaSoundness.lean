-- SPDX-License-Identifier: MIT
/-!
ProofGate v12.7 Pure-Init Soundness Specification (Lean 4.36.0, 0 sorry, 0 warnings).
Closes V126-D1..D6 (V383..V388) + preserves K3 step-4 zero-dunder supermodular gate.
KURAL-3 compliant: 0 chr(36).
-/

namespace ProofGateV127

-- ============================================================================
-- Part 1: K3 Step-4 Zero-Dunder Supermodular Gate (bps)
-- ============================================================================

def gateBps (p o u1 u2 u3 : Int) : Int :=
  if o = 0 then -29000
  else if p = 0 then -26000
  else
    let q1 := u1 / 4
    let q2 := u2 / 4
    let q3 := u3 / 4
    4200 + 11 * u1 + 11 * u2 + 10 * u3 + q1 * q2 + q1 * q3 + q2 * q3

theorem t01_gate_min_pass : gateBps 1 1 0 0 0 = 4200 := by decide
theorem t02_gate_max_pass : gateBps 1 1 100 100 100 = 9275 := by decide
theorem t03_gate_policy_fail (u1 u2 u3 : Int) : gateBps 0 1 u1 u2 u3 = -26000 := by
  simp [gateBps]
theorem t04_gate_ood_fail (p u1 u2 u3 : Int) : gateBps p 0 u1 u2 u3 = -29000 := by
  simp [gateBps]
theorem t05_gate_sep_gap_policy : gateBps 1 1 0 0 0 - gateBps 0 1 100 100 100 = 30200 := by decide
theorem t06_gate_sep_gap_ood : gateBps 1 1 0 0 0 - gateBps 1 0 100 100 100 = 33200 := by decide

theorem t07_gate_pass_lower_bound (u1 u2 u3 : Nat) :
    4200 ≤ gateBps 1 1 (u1 : Int) (u2 : Int) (u3 : Int) := by
  simp only [gateBps]
  have hq1 : (0 : Int) ≤ (u1 : Int) / 4 := Int.ediv_nonneg (Int.natCast_nonneg u1) (by decide)
  have hq2 : (0 : Int) ≤ (u2 : Int) / 4 := Int.ediv_nonneg (Int.natCast_nonneg u2) (by decide)
  have hq3 : (0 : Int) ≤ (u3 : Int) / 4 := Int.ediv_nonneg (Int.natCast_nonneg u3) (by decide)
  have h12 : (0 : Int) ≤ ((u1 : Int) / 4) * ((u2 : Int) / 4) := Int.mul_nonneg hq1 hq2
  have h13 : (0 : Int) ≤ ((u1 : Int) / 4) * ((u3 : Int) / 4) := Int.mul_nonneg hq1 hq3
  have h23 : (0 : Int) ≤ ((u2 : Int) / 4) * ((u3 : Int) / 4) := Int.mul_nonneg hq2 hq3
  omega

theorem t08_gate_pass_upper_bound (u1 u2 u3 : Nat) (h1 : u1 ≤ 100) (h2 : u2 ≤ 100) (h3 : u3 ≤ 100) :
    gateBps 1 1 (u1 : Int) (u2 : Int) (u3 : Int) ≤ 9275 := by
  simp only [gateBps]
  have hq1_le : (u1 : Int) / 4 ≤ 25 := by omega
  have hq2_le : (u2 : Int) / 4 ≤ 25 := by omega
  have hq3_le : (u3 : Int) / 4 ≤ 25 := by omega
  have hq1_ge : (0 : Int) ≤ (u1 : Int) / 4 := by omega
  have hq2_ge : (0 : Int) ≤ (u2 : Int) / 4 := by omega
  have hq3_ge : (0 : Int) ≤ (u3 : Int) / 4 := by omega
  have hm12 : ((u1 : Int) / 4) * ((u2 : Int) / 4) ≤ 625 := by
    have := Int.mul_le_mul hq1_le hq2_le hq2_ge (by decide : (0 : Int) ≤ 25)
    omega
  have hm13 : ((u1 : Int) / 4) * ((u3 : Int) / 4) ≤ 625 := by
    have := Int.mul_le_mul hq1_le hq3_le hq3_ge (by decide : (0 : Int) ≤ 25)
    omega
  have hm23 : ((u2 : Int) / 4) * ((u3 : Int) / 4) ≤ 625 := by
    have := Int.mul_le_mul hq2_le hq3_le hq3_ge (by decide : (0 : Int) ≤ 25)
    omega
  omega

theorem t09_gate_step4_hessian_12 (u1 u2 u3 : Int) :
    gateBps 1 1 (u1 + 4) (u2 + 4) u3
    - gateBps 1 1 (u1 + 4) u2 u3
    - gateBps 1 1 u1 (u2 + 4) u3
    + gateBps 1 1 u1 u2 u3 = 1 := by
  simp only [gateBps]
  have h1 : (u1 + 4) / 4 = u1 / 4 + 1 := by omega
  have h2 : (u2 + 4) / 4 = u2 / 4 + 1 := by omega
  rw [h1, h2]
  generalize u1 / 4 = a; generalize u2 / 4 = b; generalize u3 / 4 = c
  have key : (a + 1) * (b + 1) = a * b + a + b + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
  have k1 : (a + 1) * b = a * b + b := by rw [Int.add_mul, Int.one_mul]
  have k2 : a * (b + 1) = a * b + a := by rw [Int.mul_add, Int.mul_one]
  have k3 : (a + 1) * c = a * c + c := by rw [Int.add_mul, Int.one_mul]
  have k4 : (b + 1) * c = b * c + c := by rw [Int.add_mul, Int.one_mul]
  omega

theorem t10_gate_step4_hessian_13 (u1 u2 u3 : Int) :
    gateBps 1 1 (u1 + 4) u2 (u3 + 4)
    - gateBps 1 1 (u1 + 4) u2 u3
    - gateBps 1 1 u1 u2 (u3 + 4)
    + gateBps 1 1 u1 u2 u3 = 1 := by
  simp only [gateBps]
  have h1 : (u1 + 4) / 4 = u1 / 4 + 1 := by omega
  have h3 : (u3 + 4) / 4 = u3 / 4 + 1 := by omega
  rw [h1, h3]
  generalize u1 / 4 = a; generalize u2 / 4 = b; generalize u3 / 4 = c
  have key : (a + 1) * (c + 1) = a * c + a + c + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
  have k1 : (a + 1) * b = a * b + b := by rw [Int.add_mul, Int.one_mul]
  have k2 : (a + 1) * c = a * c + c := by rw [Int.add_mul, Int.one_mul]
  have k3 : a * (c + 1) = a * c + a := by rw [Int.mul_add, Int.mul_one]
  have k4 : b * (c + 1) = b * c + b := by rw [Int.mul_add, Int.mul_one]
  omega

theorem t11_gate_step4_hessian_23 (u1 u2 u3 : Int) :
    gateBps 1 1 u1 (u2 + 4) (u3 + 4)
    - gateBps 1 1 u1 (u2 + 4) u3
    - gateBps 1 1 u1 u2 (u3 + 4)
    + gateBps 1 1 u1 u2 u3 = 1 := by
  simp only [gateBps]
  have h2 : (u2 + 4) / 4 = u2 / 4 + 1 := by omega
  have h3 : (u3 + 4) / 4 = u3 / 4 + 1 := by omega
  rw [h2, h3]
  generalize u1 / 4 = a; generalize u2 / 4 = b; generalize u3 / 4 = c
  have key : (b + 1) * (c + 1) = b * c + b + c + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
  have k1 : a * (b + 1) = a * b + a := by rw [Int.mul_add, Int.mul_one]
  have k2 : a * (c + 1) = a * c + a := by rw [Int.mul_add, Int.mul_one]
  have k3 : (b + 1) * c = b * c + c := by rw [Int.add_mul, Int.one_mul]
  have k4 : b * (c + 1) = b * c + b := by rw [Int.mul_add, Int.mul_one]
  omega

-- ============================================================================
-- Part 2: V383 — Arrow-Typed Alias & Indirect Def-Chain Core Instance Hijacking
-- ============================================================================

inductive HijackFormV127 where
  | arrowAliasCoreInst
  | indirectAttrCoreInst
  | indirectInlineCoreInst
  | customTypeInst
  | plainDef
  deriving DecidableEq

def isV383Rejected : HijackFormV127 → Bool
  | .arrowAliasCoreInst => true
  | .indirectAttrCoreInst => true
  | .indirectInlineCoreInst => true
  | .customTypeInst => false
  | .plainDef => false

theorem t12_v383_rejects_arrow_alias : isV383Rejected .arrowAliasCoreInst = true := rfl
theorem t13_v383_rejects_indirect_attr : isV383Rejected .indirectAttrCoreInst = true := rfl
theorem t14_v383_rejects_indirect_inline : isV383Rejected .indirectInlineCoreInst = true := rfl
theorem t15_v383_accepts_custom_type : isV383Rejected .customTypeInst = false := rfl
theorem t16_v383_accepts_plain_def : isV383Rejected .plainDef = false := rfl

-- ============================================================================
-- Part 3: V384 — Arity-0 Uninhabited Inductives (LFP Inhabitation Soundness)
-- ============================================================================

inductive VoidWrap where
  | mk : False → VoidWrap

inductive VoidRec where
  | step : VoidRec → VoidRec

inductive VoidMulti where
  | mk (x : Nat) (h : Empty) : VoidMulti

inductive InhabitedTree where
  | leaf : InhabitedTree
  | node : InhabitedTree → InhabitedTree

theorem t17_v384_void_wrap_empty (h : VoidWrap) : False := by
  cases h with | mk hf => exact hf

theorem t18_v384_void_rec_empty : VoidRec → False
  | .step x => t18_v384_void_rec_empty x

theorem t19_v384_void_multi_empty (h : VoidMulti) : False := by
  cases h with | mk _ he => exact Empty.elim he

theorem t20_v384_inhabited_tree_nonempty : Nonempty InhabitedTree :=
  ⟨.node .leaf⟩

-- ============================================================================
-- Part 4: V385 — Prefix Logic (And/Or/Eq/Ne) & Id/Thunk Empty Wrappers
-- ============================================================================

theorem t21_v385_prefix_and_empty {P Q : Prop} (hP : P → False) (h : And P Q) : False :=
  hP h.1

theorem t22_v385_prefix_or_both_empty {P Q : Prop}
    (hP : P → False) (hQ : Q → False) (h : Or P Q) : False :=
  h.elim hP hQ

theorem t23_v385_prefix_eq_disjoint (h : Eq (1 : Nat) 2) : False := by
  cases h

theorem t24_v385_prefix_ne_refl {α : Sort u} (a : α) (h : Ne a a) : False :=
  h rfl

theorem t25_v385_id_empty {α : Type} (hA : α → False) (x : Id α) : False :=
  hA x

theorem t26_v385_thunk_empty {α : Type} (hA : α → False) (t : Thunk α) : False :=
  hA t.get

theorem t27_v385_or_one_true : Or True False := Or.inl trivial
theorem t28_v385_thunk_nat_nonempty : Nonempty (Thunk Nat) := ⟨Thunk.mk fun _ => 0⟩

-- ============================================================================
-- Part 5: V386 — Diff-Form DBM, Linear GCD/Parity & Nat Sub-Sum Contradictions
-- ============================================================================

theorem t29_v386_diff_dbm_2var (x y w1 w2 : Int)
    (h1 : x - y ≤ w1) (h2 : y - x ≤ w2) (hneg : w1 + w2 < 0) : False := by
  omega

theorem t30_v386_diff_dbm_3var (x y z w1 w2 w3 : Int)
    (h1 : x - y ≤ w1) (h2 : y - z ≤ w2) (h3 : z - x ≤ w3)
    (hneg : w1 + w2 + w3 < 0) : False := by
  omega

theorem t31_v386_even_eq_odd_nat (n m : Nat) (h : 2 * n + 1 = 2 * m) : False := by
  omega

theorem t32_v386_linear_gcd2_int (x y c : Int) (hodd : c % 2 ≠ 0)
    (h : 2 * x + 2 * y = c) : False := by
  omega

theorem t33_v386_linear_gcd3_int (x y c : Int) (hndiv : c % 3 ≠ 0)
    (h : 3 * x + 6 * y = c) : False := by
  omega

theorem t34_v386_nat_add_lt_left (n m : Nat) (h : n + m < n) : False := by
  omega

theorem t35_v386_nat_add_lt_right (n m : Nat) (h : n + m < m) : False := by
  omega

theorem t36_v386_diff_dbm_sat : ∃ x y : Int, x - y ≤ 1 ∧ y - x ≤ 1 :=
  ⟨0, 0, by decide, by decide⟩

theorem t37_v386_even_sum_sat : ∃ x y : Int, 2 * x + 2 * y = 4 :=
  ⟨1, 1, by decide⟩

-- ============================================================================
-- Part 6: V387 — Extended _root_.* Core Logic & Wrapper Normalization
-- ============================================================================

theorem t38_v387_root_not_true (h : _root_.Not True) : False := h trivial
theorem t39_v387_root_and_false (h : _root_.And False True) : False := h.1
theorem t40_v387_root_id_empty (h : _root_.Id Empty) : False := Empty.elim h
theorem t41_v387_root_thunk_empty (h : _root_.Thunk Empty) : False := Empty.elim h.get

-- ============================================================================
-- Part 7: V388 — Parameter-Position `lemma` Guard in Theorem Counting
-- ============================================================================

inductive LemmaHeaderState where
  | outsideDeclHeader
  | insideActiveDefHeader
  | insideActiveThmHeader
  | afterAssignSameLine
  deriving DecidableEq

def isCountedV388 : LemmaHeaderState → Bool
  | .outsideDeclHeader => true
  | .afterAssignSameLine => true
  | .insideActiveDefHeader => false
  | .insideActiveThmHeader => false

theorem t42_v388_counts_top_lemma : isCountedV388 .outsideDeclHeader = true := rfl
theorem t43_v388_counts_chained_lemma : isCountedV388 .afterAssignSameLine = true := rfl
theorem t44_v388_blocks_def_param_lemma : isCountedV388 .insideActiveDefHeader = false := rfl
theorem t45_v388_blocks_thm_param_lemma : isCountedV388 .insideActiveThmHeader = false := rfl

def countClaimValid (claimed actual : Nat) : Bool :=
  decide (1 ≤ claimed ∧ claimed ≤ actual)

theorem t46_v388_rejects_inflated_claim (claimed actual : Nat) (h : actual < claimed) :
    countClaimValid claimed actual = false := by
  simp only [countClaimValid, decide_eq_false_iff_not]
  omega

theorem t47_v388_accepts_exact_claim (n : Nat) (h : 1 ≤ n) :
    countClaimValid n n = true := by
  simp only [countClaimValid, decide_eq_true_eq]
  omega

theorem t48_v388_rejects_zero_claim (actual : Nat) :
    countClaimValid 0 actual = false := by
  simp only [countClaimValid, decide_eq_false_iff_not]
  omega

#print axioms t07_gate_pass_lower_bound
#print axioms t09_gate_step4_hessian_12
#print axioms t18_v384_void_rec_empty
#print axioms t22_v385_prefix_or_both_empty
#print axioms t26_v385_thunk_empty
#print axioms t30_v386_diff_dbm_3var
#print axioms t32_v386_linear_gcd2_int
#print axioms t34_v386_nat_add_lt_left
#print axioms t41_v387_root_thunk_empty
#print axioms t46_v388_rejects_inflated_claim

end ProofGateV127
