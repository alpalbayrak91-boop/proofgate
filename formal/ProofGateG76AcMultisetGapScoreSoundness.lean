-- SPDX-License-Identifier: MIT
/-!
ProofGate G76 (v0.76.2) Formal Soundness Specification (Core Lean 4, zero sorry, zero native_decide).
Covers:
1. AC-Multiset canonicalization invariance for Nat addition & multiplication, Boolean AC laws, plus non-AC counterexample.
2. Fail-closed GapScore (Demand x Defensibility) bounds, finite-guard annihilation, and exact-clone / invalid-candidate annihilation.
3. Zero-preserving Vendi VS_2 rational-integer bounds (1 <= VS_2 <= N), 3x3 non-PSD counterexample, and G76-D6 4x4 ReLU-clipped non-PSD counterexample vs exact Gram PSD guarantee.
4. Lean 4 kernel vs native_decide trust-boundary monotonicity.
5. Zero-call Pure-AST 6-Ring C_6 cyclic supermodular certification gate (G76-D10): floor, lock80, max100, separation cliff, unit-step lower bound, and +2 cyclic mixed discrete Hessian.
Zero ASCII-36 bytes.
-/

set_option warningAsError true

namespace ProofGateG76

-- 1. AC-Multiset Canonicalization Soundness

theorem ac_add_reparenthesize_and_permute (a b c d : Nat) :
    ((a + b) + c) + d = (d + a) + (c + b) := by
  omega

theorem ac_add_identity_zero (a : Nat) : a + 0 = a := by
  omega

theorem ac_mul_comm_assoc (a b c : Nat) :
    (a * b) * c = c * (b * a) := by
  rw [Nat.mul_comm (a * b) c, Nat.mul_comm a b]

theorem ac_mul_absorber_zero (a b : Nat) :
    a * 0 * b = 0 := by
  simp

theorem non_ac_sub_not_commutative :
    ∃ x y : Int, x - y ≠ y - x := by
  refine ⟨1, 0, ?_⟩
  omega

theorem positional_param_order_distinct :
    ∃ x y : Nat, x + 2 * y ≠ 2 * x + y := by
  refine ⟨1, 10, ?_⟩
  omega

theorem ac_bool_and_or_ident_absorber (x : Bool) :
    ((x && true) || false) = x ∧ (x && false) = false ∧ (x || true) = true := by
  cases x <;> decide

-- 2. Fail-Closed GapScore (Scaled Integer [0..10000] Unit-Sphere Arithmetic)

def gapScoreBps (demandBps maxSimBps : Nat) (isValid : Bool) : Nat :=
  if isValid then
    if maxSimBps ≤ 10000 then
      (demandBps * (10000 - maxSimBps)) / 10000
    else 0
  else 0

def gapScoreFiniteBps (demandBps maxSimBps : Nat) (isFinite isValid : Bool) : Nat :=
  if isFinite then gapScoreBps demandBps maxSimBps isValid else 0

theorem gapScore_exact_clone_zero (demandBps : Nat) (isValid : Bool) :
    gapScoreBps demandBps 10000 isValid = 0 := by
  unfold gapScoreBps
  cases isValid <;> simp

theorem gapScore_invalid_zero (demandBps maxSimBps : Nat) :
    gapScoreBps demandBps maxSimBps false = 0 := by
  rfl

theorem gapScore_nonfinite_zero (demandBps maxSimBps : Nat) (isValid : Bool) :
    gapScoreFiniteBps demandBps maxSimBps false isValid = 0 := by
  rfl

theorem gapScore_le_demand (demandBps maxSimBps : Nat) (isValid : Bool) :
    gapScoreBps demandBps maxSimBps isValid ≤ demandBps := by
  unfold gapScoreBps
  cases isValid
  · simp
  · simp only [ite_true]
    split
    · have h1 : 10000 - maxSimBps ≤ 10000 := by omega
      have h2 : demandBps * (10000 - maxSimBps) ≤ demandBps * 10000 := Nat.mul_le_mul_left demandBps h1
      have h3 : (demandBps * (10000 - maxSimBps)) / 10000 ≤ (demandBps * 10000) / 10000 :=
        Nat.div_le_div_right h2
      have h4 : (demandBps * 10000) / 10000 = demandBps := by
        rw [Nat.mul_div_cancel _ (by decide : 0 < 10000)]
      omega
    · omega

-- 3. Zero-Preserving Vendi VS_2 Integer Bounds & PSD Soundness (G76-D4, G76-D6)

theorem vendi_vs2_bounds (n frobSq : Nat) (hn : 0 < n) (hlo : n ≤ frobSq) (hhi : frobSq ≤ n * n) :
    1 ≤ (n * n) / frobSq ∧ (n * n) / frobSq ≤ n := by
  have hfpos : 0 < frobSq := Nat.lt_of_lt_of_le hn hlo
  constructor
  · exact (Nat.le_div_iff_mul_le hfpos).2 (by simpa using hhi)
  · exact (Nat.div_le_iff_le_mul_add_pred hfpos).2 (by
      have hmul : n * n ≤ frobSq * n := by
        have h := Nat.mul_le_mul_left n hlo
        rwa [Nat.mul_comm n frobSq] at h
      omega)

/-- Scaled by 10: K = [[10,9,9],[9,10,-9],[9,-9,10]] has v^T K v = -24 < 0 for v = (1,-1,-1). -/
theorem non_psd_3x3_quadratic_form_negative :
    let v0 : Int := 1; let v1 : Int := -1; let v2 : Int := -1
    10 * v0 * v0 + 10 * v1 * v1 + 10 * v2 * v2
      + 2 * 9 * v0 * v1 + 2 * 9 * v0 * v2 + 2 * (-9) * v1 * v2 < 0 := by
  decide

/-- G76-D6 witness: 4 circle vectors at 0,35,70,105 deg scaled by 1000 have
    cos(35)=819, cos(70)=342, cos(105)=-259 -> ReLU-clipped to 0.
    With v = (10, -15, 15, -10), v^T K_relu v < 0 (non-PSD). -/
theorem relu_clipped_circle_4x4_non_psd :
    let v0 : Int := 10; let v1 : Int := -15; let v2 : Int := 15; let v3 : Int := -10
    let d : Int := 1000
    let c35 : Int := 819
    let c70 : Int := 342
    let c105_relu : Int := 0
    d * (v0*v0 + v1*v1 + v2*v2 + v3*v3)
      + 2 * c35 * (v0*v1 + v1*v2 + v2*v3)
      + 2 * c70 * (v0*v2 + v1*v3)
      + 2 * c105_relu * (v0*v3) < 0 := by
  decide

private theorem int_sq_nonneg (z : Int) : 0 ≤ z * z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -z := by omega
    have hsq : (-z) * (-z) = z * z := Int.neg_mul_neg z z
    rw [← hsq]
    exact Int.mul_nonneg hneg hneg

/-- G76-D6 positive guarantee: exact Gram quadratic form for any 2D vectors is always >= 0. -/
theorem gram_2d_quadratic_form_nonneg (x0 y0 x1 y1 x2 y2 x3 y3 v0 v1 v2 v3 : Int) :
    0 ≤ (v0 * x0 + v1 * x1 + v2 * x2 + v3 * x3) * (v0 * x0 + v1 * x1 + v2 * x2 + v3 * x3)
      + (v0 * y0 + v1 * y1 + v2 * y2 + v3 * y3) * (v0 * y0 + v1 * y1 + v2 * y2 + v3 * y3) := by
  have h1 := int_sq_nonneg (v0 * x0 + v1 * x1 + v2 * x2 + v3 * x3)
  have h2 := int_sq_nonneg (v0 * y0 + v1 * y1 + v2 * y2 + v3 * y3)
  omega

-- 4. Lean 4 Kernel-vs-Native-Reflection Trust Boundary

inductive TrustTier where
  | kernelPure
  | nativeReflection
  | unsound
  deriving DecidableEq, Repr

def tierRank : TrustTier → Nat
  | .kernelPure => 2
  | .nativeReflection => 1
  | .unsound => 0

def classifyTrust (hasUnsound hasNative : Bool) : TrustTier :=
  if hasUnsound then .unsound
  else if hasNative then .nativeReflection
  else .kernelPure

theorem trust_unsound_dominates_native (hasNative : Bool) :
    classifyTrust true hasNative = .unsound := by
  rfl

theorem trust_native_strictly_below_kernel :
    tierRank (classifyTrust false true) < tierRank (classifyTrust false false) := by
  decide

theorem trust_tier_monotone_unsound (hasNative : Bool) :
    tierRank (classifyTrust true hasNative) ≤ tierRank (classifyTrust false hasNative) := by
  cases hasNative <;> decide

-- 5. Zero-Call Pure-AST 6-Ring C_6 Cyclic Supermodular Gate (G76-D10)

def g76SixRingRaw (a b c d e f : Int) : Int :=
  10 * (a + b + c + d + e + f)
    + 2 * (a * b + b * c + c * d + d * e + e * f + f * a)
    - 43200

def g76SixRingGate (a b c d e f : Int) : Int :=
  if a < 0 ∨ a > 100 ∨ b < 0 ∨ b > 100 ∨ c < 0 ∨ c > 100
     ∨ d < 0 ∨ d > 100 ∨ e < 0 ∨ e > 100 ∨ f < 0 ∨ f > 100 then
    -31000
  else if a < 60 ∨ b < 60 ∨ c < 60 ∨ d < 60 ∨ e < 60 ∨ f < 60 then
    -28500
  else
    g76SixRingRaw a b c d e f

theorem g76_six_ring_min_60 : g76SixRingGate 60 60 60 60 60 60 = 3600 := by
  decide

theorem g76_six_ring_lock_80 : g76SixRingGate 80 80 80 80 80 80 = 38400 := by
  decide

theorem g76_six_ring_max_100 : g76SixRingGate 100 100 100 100 100 100 = 82800 := by
  decide

theorem g76_six_ring_cliff_32100 :
    g76SixRingGate 60 60 60 60 60 60 - g76SixRingGate 59 60 60 60 60 60 = 32100 := by
  decide

theorem g76_six_ring_cyclic_hessian_eq_2 (a b c d e f : Int) :
    g76SixRingRaw (a + 1) (b + 1) c d e f
      - g76SixRingRaw (a + 1) b c d e f
      - g76SixRingRaw a (b + 1) c d e f
      + g76SixRingRaw a b c d e f = 2 := by
  unfold g76SixRingRaw
  have h1 : (a + 1) * (b + 1) = a * b + a + b + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]; omega
  have h2 : (a + 1) * b = a * b + b := by
    rw [Int.add_mul, Int.one_mul]
  have h3 : a * (b + 1) = a * b + a := by
    rw [Int.mul_add, Int.mul_one]
  have h4 : (b + 1) * c = b * c + c := by
    rw [Int.add_mul, Int.one_mul]
  have h5 : f * (a + 1) = f * a + f := by
    rw [Int.mul_add, Int.mul_one]
  omega

theorem g76_six_ring_unit_step_ge_250 (a b c d e f : Int)
    (hb : 60 ≤ b) (hf : 60 ≤ f) :
    g76SixRingRaw (a + 1) b c d e f - g76SixRingRaw a b c d e f ≥ 250 := by
  unfold g76SixRingRaw
  have h1 : (a + 1) * b = a * b + b := by
    rw [Int.add_mul, Int.one_mul]
  have h2 : f * (a + 1) = f * a + f := by
    rw [Int.mul_add, Int.mul_one]
  omega

#print axioms ac_add_reparenthesize_and_permute
#print axioms ac_add_identity_zero
#print axioms ac_mul_comm_assoc
#print axioms ac_mul_absorber_zero
#print axioms non_ac_sub_not_commutative
#print axioms positional_param_order_distinct
#print axioms ac_bool_and_or_ident_absorber
#print axioms gapScore_exact_clone_zero
#print axioms gapScore_invalid_zero
#print axioms gapScore_nonfinite_zero
#print axioms gapScore_le_demand
#print axioms vendi_vs2_bounds
#print axioms non_psd_3x3_quadratic_form_negative
#print axioms relu_clipped_circle_4x4_non_psd
#print axioms gram_2d_quadratic_form_nonneg
#print axioms trust_unsound_dominates_native
#print axioms trust_native_strictly_below_kernel
#print axioms trust_tier_monotone_unsound
#print axioms g76_six_ring_min_60
#print axioms g76_six_ring_lock_80
#print axioms g76_six_ring_max_100
#print axioms g76_six_ring_cliff_32100
#print axioms g76_six_ring_cyclic_hessian_eq_2
#print axioms g76_six_ring_unit_step_ge_250

end ProofGateG76
