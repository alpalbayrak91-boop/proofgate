-- SPDX-License-Identifier: MIT
-- SPDX-FileCopyrightText: 2026 AlpLab Research
-- SPDX-License-Identifier: Apache-2.0
-- ProofGate PG-34 v4.0 CI Integration & Dual-Coupled Supermodular Gate Soundness (Lean 4.36.0)
-- Zero external imports (Pure-Init), zero sorry, zero axiom, 100% #print axioms coverage.

set_option autoImplicit false
set_option warningAsError true

namespace ProofGatePg34V4Ci

/-- Pure-integer 5-slot dual-coupled supermodular readiness gate mirroring `pg34_v4_gate_bps`. -/
def pg34V4GateBps (s1 s2 s3 s4 s5 : Int) : Int :=
  if s1 < 0 ∨ s1 > 100 ∨ s2 < 0 ∨ s2 > 100 ∨ s3 < 0 ∨ s3 > 100 ∨ s4 < 0 ∨ s4 > 100 ∨ s5 < 0 ∨ s5 > 100 then
    -29000
  else if s1 < 60 ∨ s2 < 60 ∨ s3 < 60 ∨ s4 < 60 ∨ s5 < 60 then
    -26000
  else
    4200
    + 2 * (s1 - 60)
    + 2 * (s2 - 60)
    + 2 * (s3 - 60)
    + 2 * (s4 - 60)
    + 2 * (s5 - 60)
    + 2 * ((s1 - 60) * (s2 - 60))
    + 2 * ((s3 - 60) * (s4 - 60))

/-- 5-kernel paranoid quorum model (official + con-leche + con-ron + nanoda + lean4lean). -/
def paranoidQuorumAccept (official conLeche conRon nanoda lean4lean : Bool) : Bool :=
  official && conLeche && conRon && nanoda && lean4lean

/-- Native-eval & interpolated-string guard model mirroring `audit_lean436_native_and_interp_v4`. -/
def lean436NativeGuardAccept (hasDecideNative hasNativeEqTrue hasNativeAxiom hasInterpEscape : Bool) : Bool :=
  (!hasDecideNative) && (!hasNativeEqTrue) && (!hasNativeAxiom) && (!hasInterpEscape)

/-- Combined CI v4 gate verdict: requires paranoid cache key, 5-kernel quorum, and native-eval hygiene. -/
def ciV4Accept (cacheKeyOk quorumOk nativeGuardOk : Bool) : Bool :=
  cacheKeyOk && quorumOk && nativeGuardOk

theorem gate_ood_reject (s1 s2 s3 s4 s5 : Int)
    (h : s1 < 0 ∨ s1 > 100 ∨ s2 < 0 ∨ s2 > 100 ∨ s3 < 0 ∨ s3 > 100 ∨ s4 < 0 ∨ s4 > 100 ∨ s5 < 0 ∨ s5 > 100) :
    pg34V4GateBps s1 s2 s3 s4 s5 = -29000 := by
  unfold pg34V4GateBps
  simp [h]

theorem gate_floor_reject (s1 s2 s3 s4 s5 : Int)
    (h_in : 0 ≤ s1 ∧ s1 ≤ 100 ∧ 0 ≤ s2 ∧ s2 ≤ 100 ∧ 0 ≤ s3 ∧ s3 ≤ 100 ∧ 0 ≤ s4 ∧ s4 ≤ 100 ∧ 0 ≤ s5 ∧ s5 ≤ 100)
    (h_low : s1 < 60 ∨ s2 < 60 ∨ s3 < 60 ∨ s4 < 60 ∨ s5 < 60) :
    pg34V4GateBps s1 s2 s3 s4 s5 = -26000 := by
  unfold pg34V4GateBps
  have h_not_ood : ¬ (s1 < 0 ∨ s1 > 100 ∨ s2 < 0 ∨ s2 > 100 ∨ s3 < 0 ∨ s3 > 100 ∨ s4 < 0 ∨ s4 > 100 ∨ s5 < 0 ∨ s5 > 100) := by
    omega
  simp [h_not_ood, h_low]

theorem gate_pass_lower_bound (s1 s2 s3 s4 s5 : Int)
    (h : 60 ≤ s1 ∧ s1 ≤ 100 ∧ 60 ≤ s2 ∧ s2 ≤ 100 ∧ 60 ≤ s3 ∧ s3 ≤ 100 ∧ 60 ≤ s4 ∧ s4 ≤ 100 ∧ 60 ≤ s5 ∧ s5 ≤ 100) :
    4200 ≤ pg34V4GateBps s1 s2 s3 s4 s5 := by
  unfold pg34V4GateBps
  have h_not_ood : ¬ (s1 < 0 ∨ s1 > 100 ∨ s2 < 0 ∨ s2 > 100 ∨ s3 < 0 ∨ s3 > 100 ∨ s4 < 0 ∨ s4 > 100 ∨ s5 < 0 ∨ s5 > 100) := by
    omega
  have h_not_low : ¬ (s1 < 60 ∨ s2 < 60 ∨ s3 < 60 ∨ s4 < 60 ∨ s5 < 60) := by
    omega
  simp only [h_not_ood, h_not_low, ↓reduceIte]
  have h12 : 0 ≤ (s1 - 60) * (s2 - 60) := Int.mul_nonneg (by omega) (by omega)
  have h34 : 0 ≤ (s3 - 60) * (s4 - 60) := Int.mul_nonneg (by omega) (by omega)
  omega

theorem gate_pass_upper_bound (s1 s2 s3 s4 s5 : Int)
    (h : 60 ≤ s1 ∧ s1 ≤ 100 ∧ 60 ≤ s2 ∧ s2 ≤ 100 ∧ 60 ≤ s3 ∧ s3 ≤ 100 ∧ 60 ≤ s4 ∧ s4 ≤ 100 ∧ 60 ≤ s5 ∧ s5 ≤ 100) :
    pg34V4GateBps s1 s2 s3 s4 s5 ≤ 11000 := by
  unfold pg34V4GateBps
  have h_not_ood : ¬ (s1 < 0 ∨ s1 > 100 ∨ s2 < 0 ∨ s2 > 100 ∨ s3 < 0 ∨ s3 > 100 ∨ s4 < 0 ∨ s4 > 100 ∨ s5 < 0 ∨ s5 > 100) := by
    omega
  have h_not_low : ¬ (s1 < 60 ∨ s2 < 60 ∨ s3 < 60 ∨ s4 < 60 ∨ s5 < 60) := by
    omega
  simp only [h_not_ood, h_not_low, ↓reduceIte]
  have h12 : (s1 - 60) * (s2 - 60) ≤ 1600 := by
    have a1 : (s1 - 60) * (s2 - 60) ≤ 40 * (s2 - 60) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have a2 : 40 * (s2 - 60) ≤ 40 * 40 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  have h34 : (s3 - 60) * (s4 - 60) ≤ 1600 := by
    have b1 : (s3 - 60) * (s4 - 60) ≤ 40 * (s4 - 60) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have b2 : 40 * (s4 - 60) ≤ 40 * 40 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  omega

theorem gate_separation_gap (s1 s2 s3 s4 s5 t1 t2 t3 t4 t5 : Int)
    (hp : 60 ≤ s1 ∧ s1 ≤ 100 ∧ 60 ≤ s2 ∧ s2 ≤ 100 ∧ 60 ≤ s3 ∧ s3 ≤ 100 ∧ 60 ≤ s4 ∧ s4 ≤ 100 ∧ 60 ≤ s5 ∧ s5 ≤ 100)
    (hf_in : 0 ≤ t1 ∧ t1 ≤ 100 ∧ 0 ≤ t2 ∧ t2 ≤ 100 ∧ 0 ≤ t3 ∧ t3 ≤ 100 ∧ 0 ≤ t4 ∧ t4 ≤ 100 ∧ 0 ≤ t5 ∧ t5 ≤ 100)
    (hf_low : t1 < 60 ∨ t2 < 60 ∨ t3 < 60 ∨ t4 < 60 ∨ t5 < 60) :
    pg34V4GateBps s1 s2 s3 s4 s5 - pg34V4GateBps t1 t2 t3 t4 t5 ≥ 30200 := by
  have h1 := gate_pass_lower_bound s1 s2 s3 s4 s5 hp
  have h2 := gate_floor_reject t1 t2 t3 t4 t5 hf_in hf_low
  omega

theorem gate_mixed_hessian_12 (s1 s2 s3 s4 s5 : Int)
    (h : 60 ≤ s1 ∧ s1 + 1 ≤ 100 ∧ 60 ≤ s2 ∧ s2 + 1 ≤ 100 ∧ 60 ≤ s3 ∧ s3 ≤ 100 ∧ 60 ≤ s4 ∧ s4 ≤ 100 ∧ 60 ≤ s5 ∧ s5 ≤ 100) :
    pg34V4GateBps (s1 + 1) (s2 + 1) s3 s4 s5
    - pg34V4GateBps (s1 + 1) s2 s3 s4 s5
    - pg34V4GateBps s1 (s2 + 1) s3 s4 s5
    + pg34V4GateBps s1 s2 s3 s4 s5 = 2 := by
  unfold pg34V4GateBps
  have h1 : ¬ (s1 + 1 < 0 ∨ s1 + 1 > 100 ∨ s2 + 1 < 0 ∨ s2 + 1 > 100 ∨ s3 < 0 ∨ s3 > 100 ∨ s4 < 0 ∨ s4 > 100 ∨ s5 < 0 ∨ s5 > 100) := by omega
  have h2 : ¬ (s1 + 1 < 60 ∨ s2 + 1 < 60 ∨ s3 < 60 ∨ s4 < 60 ∨ s5 < 60) := by omega
  have h3 : ¬ (s1 + 1 < 0 ∨ s1 + 1 > 100 ∨ s2 < 0 ∨ s2 > 100 ∨ s3 < 0 ∨ s3 > 100 ∨ s4 < 0 ∨ s4 > 100 ∨ s5 < 0 ∨ s5 > 100) := by omega
  have h4 : ¬ (s1 + 1 < 60 ∨ s2 < 60 ∨ s3 < 60 ∨ s4 < 60 ∨ s5 < 60) := by omega
  have h5 : ¬ (s1 < 0 ∨ s1 > 100 ∨ s2 + 1 < 0 ∨ s2 + 1 > 100 ∨ s3 < 0 ∨ s3 > 100 ∨ s4 < 0 ∨ s4 > 100 ∨ s5 < 0 ∨ s5 > 100) := by omega
  have h6 : ¬ (s1 < 60 ∨ s2 + 1 < 60 ∨ s3 < 60 ∨ s4 < 60 ∨ s5 < 60) := by omega
  have h7 : ¬ (s1 < 0 ∨ s1 > 100 ∨ s2 < 0 ∨ s2 > 100 ∨ s3 < 0 ∨ s3 > 100 ∨ s4 < 0 ∨ s4 > 100 ∨ s5 < 0 ∨ s5 > 100) := by omega
  have h8 : ¬ (s1 < 60 ∨ s2 < 60 ∨ s3 < 60 ∨ s4 < 60 ∨ s5 < 60) := by omega
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte]
  have e1 : (s1 + 1 - 60) * (s2 + 1 - 60) = (s1 - 60) * (s2 - 60) + (s1 - 60) + (s2 - 60) + 1 := by
    have a : s1 + 1 - 60 = (s1 - 60) + 1 := by omega
    have b : s2 + 1 - 60 = (s2 - 60) + 1 := by omega
    rw [a, b, Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have e2 : (s1 + 1 - 60) * (s2 - 60) = (s1 - 60) * (s2 - 60) + (s2 - 60) := by
    have a : s1 + 1 - 60 = (s1 - 60) + 1 := by omega
    rw [a, Int.add_mul]
    omega
  have e3 : (s1 - 60) * (s2 + 1 - 60) = (s1 - 60) * (s2 - 60) + (s1 - 60) := by
    have b : s2 + 1 - 60 = (s2 - 60) + 1 := by omega
    rw [b, Int.mul_add]
    omega
  omega

theorem gate_mixed_hessian_34 (s1 s2 s3 s4 s5 : Int)
    (h : 60 ≤ s1 ∧ s1 ≤ 100 ∧ 60 ≤ s2 ∧ s2 ≤ 100 ∧ 60 ≤ s3 ∧ s3 + 1 ≤ 100 ∧ 60 ≤ s4 ∧ s4 + 1 ≤ 100 ∧ 60 ≤ s5 ∧ s5 ≤ 100) :
    pg34V4GateBps s1 s2 (s3 + 1) (s4 + 1) s5
    - pg34V4GateBps s1 s2 (s3 + 1) s4 s5
    - pg34V4GateBps s1 s2 s3 (s4 + 1) s5
    + pg34V4GateBps s1 s2 s3 s4 s5 = 2 := by
  unfold pg34V4GateBps
  have h1 : ¬ (s1 < 0 ∨ s1 > 100 ∨ s2 < 0 ∨ s2 > 100 ∨ s3 + 1 < 0 ∨ s3 + 1 > 100 ∨ s4 + 1 < 0 ∨ s4 + 1 > 100 ∨ s5 < 0 ∨ s5 > 100) := by omega
  have h2 : ¬ (s1 < 60 ∨ s2 < 60 ∨ s3 + 1 < 60 ∨ s4 + 1 < 60 ∨ s5 < 60) := by omega
  have h3 : ¬ (s1 < 0 ∨ s1 > 100 ∨ s2 < 0 ∨ s2 > 100 ∨ s3 + 1 < 0 ∨ s3 + 1 > 100 ∨ s4 < 0 ∨ s4 > 100 ∨ s5 < 0 ∨ s5 > 100) := by omega
  have h4 : ¬ (s1 < 60 ∨ s2 < 60 ∨ s3 + 1 < 60 ∨ s4 < 60 ∨ s5 < 60) := by omega
  have h5 : ¬ (s1 < 0 ∨ s1 > 100 ∨ s2 < 0 ∨ s2 > 100 ∨ s3 < 0 ∨ s3 > 100 ∨ s4 + 1 < 0 ∨ s4 + 1 > 100 ∨ s5 < 0 ∨ s5 > 100) := by omega
  have h6 : ¬ (s1 < 60 ∨ s2 < 60 ∨ s3 < 60 ∨ s4 + 1 < 60 ∨ s5 < 60) := by omega
  have h7 : ¬ (s1 < 0 ∨ s1 > 100 ∨ s2 < 0 ∨ s2 > 100 ∨ s3 < 0 ∨ s3 > 100 ∨ s4 < 0 ∨ s4 > 100 ∨ s5 < 0 ∨ s5 > 100) := by omega
  have h8 : ¬ (s1 < 60 ∨ s2 < 60 ∨ s3 < 60 ∨ s4 < 60 ∨ s5 < 60) := by omega
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte]
  have e1 : (s3 + 1 - 60) * (s4 + 1 - 60) = (s3 - 60) * (s4 - 60) + (s3 - 60) + (s4 - 60) + 1 := by
    have a : s3 + 1 - 60 = (s3 - 60) + 1 := by omega
    have b : s4 + 1 - 60 = (s4 - 60) + 1 := by omega
    rw [a, b, Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have e2 : (s3 + 1 - 60) * (s4 - 60) = (s3 - 60) * (s4 - 60) + (s4 - 60) := by
    have a : s3 + 1 - 60 = (s3 - 60) + 1 := by omega
    rw [a, Int.add_mul]
    omega
  have e3 : (s3 - 60) * (s4 + 1 - 60) = (s3 - 60) * (s4 - 60) + (s3 - 60) := by
    have b : s4 + 1 - 60 = (s4 - 60) + 1 := by omega
    rw [b, Int.mul_add]
    omega
  omega

theorem gate_strict_mono_s5 (s1 s2 s3 s4 s5 : Int)
    (h : 60 ≤ s1 ∧ s1 ≤ 100 ∧ 60 ≤ s2 ∧ s2 ≤ 100 ∧ 60 ≤ s3 ∧ s3 ≤ 100 ∧ 60 ≤ s4 ∧ s4 ≤ 100 ∧ 60 ≤ s5 ∧ s5 + 1 ≤ 100) :
    pg34V4GateBps s1 s2 s3 s4 (s5 + 1) - pg34V4GateBps s1 s2 s3 s4 s5 = 2 := by
  unfold pg34V4GateBps
  have h1 : ¬ (s1 < 0 ∨ s1 > 100 ∨ s2 < 0 ∨ s2 > 100 ∨ s3 < 0 ∨ s3 > 100 ∨ s4 < 0 ∨ s4 > 100 ∨ s5 + 1 < 0 ∨ s5 + 1 > 100) := by omega
  have h2 : ¬ (s1 < 60 ∨ s2 < 60 ∨ s3 < 60 ∨ s4 < 60 ∨ s5 + 1 < 60) := by omega
  have h3 : ¬ (s1 < 0 ∨ s1 > 100 ∨ s2 < 0 ∨ s2 > 100 ∨ s3 < 0 ∨ s3 > 100 ∨ s4 < 0 ∨ s4 > 100 ∨ s5 < 0 ∨ s5 > 100) := by omega
  have h4 : ¬ (s1 < 60 ∨ s2 < 60 ∨ s3 < 60 ∨ s4 < 60 ∨ s5 < 60) := by omega
  simp only [h1, h2, h3, h4, ↓reduceIte]
  omega

theorem paranoid_quorum_rejects_any_dissent (o cl cr na ll : Bool)
    (h : o = false ∨ cl = false ∨ cr = false ∨ na = false ∨ ll = false) :
    paranoidQuorumAccept o cl cr na ll = false := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [paranoidQuorumAccept]

theorem paranoid_quorum_accept_iff_all_five (o cl cr na ll : Bool) :
    paranoidQuorumAccept o cl cr na ll = true ↔
      (o = true ∧ cl = true ∧ cr = true ∧ na = true ∧ ll = true) := by
  cases o <;> cases cl <;> cases cr <;> cases na <;> cases ll <;> simp [paranoidQuorumAccept]

theorem native_guard_rejects_decide_plus_native (a b c : Bool) :
    lean436NativeGuardAccept true a b c = false := by
  simp [lean436NativeGuardAccept]

theorem native_guard_rejects_native_eq_true (a b c : Bool) :
    lean436NativeGuardAccept a true b c = false := by
  simp [lean436NativeGuardAccept]

theorem native_guard_rejects_native_axiom (a b c : Bool) :
    lean436NativeGuardAccept a b true c = false := by
  simp [lean436NativeGuardAccept]

theorem native_guard_rejects_interp_escape (a b c : Bool) :
    lean436NativeGuardAccept a b c true = false := by
  simp [lean436NativeGuardAccept]

theorem ci_v4_accept_implies_all_pillars (ck q ng : Bool)
    (h : ciV4Accept ck q ng = true) :
    ck = true ∧ q = true ∧ ng = true := by
  cases ck <;> cases q <;> cases ng <;> simp_all [ciV4Accept]

#print axioms gate_ood_reject
#print axioms gate_floor_reject
#print axioms gate_pass_lower_bound
#print axioms gate_pass_upper_bound
#print axioms gate_separation_gap
#print axioms gate_mixed_hessian_12
#print axioms gate_mixed_hessian_34
#print axioms gate_strict_mono_s5
#print axioms paranoid_quorum_rejects_any_dissent
#print axioms paranoid_quorum_accept_iff_all_five
#print axioms native_guard_rejects_decide_plus_native
#print axioms native_guard_rejects_native_eq_true
#print axioms native_guard_rejects_native_axiom
#print axioms native_guard_rejects_interp_escape
#print axioms ci_v4_accept_implies_all_pillars

end ProofGatePg34V4Ci
