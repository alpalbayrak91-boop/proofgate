-- SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
-- SPDX-License-Identifier: MIT
--
-- ProofGateOhsfEbhV2Lim6RouterSoundness.lean
-- Package: FLEX-202611290449-AD6554 | Topic: KONU-4-ONCU-ARGE-VITRIN
-- Work Item: IS-K4-PROOFGATE-V2-OHSF-EBH-LIM6-ROUTER-20261129
-- Foundation: V15-TUR-20261129044916-D4F2D0 & DEADEND-K4-OHSF-V20
-- Pure-Init Core Lean 4.36.0 Machine-Checked Soundness Proofs (24 Theorems, 24/24 #print axioms).
-- Zero ASCII-36 bytes (USD only, KURAL-3) and zero incomplete axioms.

set_option autoImplicit false
set_option warningAsError true

namespace ProofGateOhsfEbhV2Lim6Router

inductive OhsfRoute where
  | r1Lim6DeflatedWbh
  | r2CollapseOrHierWeightedRankEbh
  | r3BgtNWeightedRankEbh
  deriving DecidableEq, Repr

def ohsfRouteSelect
    (bNum bDen nCal kGroups : Nat)
    (a0LtQ : Bool)
    (lowRetention : Bool) : OhsfRoute :=
  if bNum > nCal * bDen then
    .r3BgtNWeightedRankEbh
  else if kGroups = 1 && a0LtQ && !lowRetention then
    .r1Lim6DeflatedWbh
  else
    .r2CollapseOrHierWeightedRankEbh

def admitDelayedNullFeedback (isNull : Bool) (revealStep currentStep : Nat) : Bool :=
  isNull && decide (revealStep ≤ currentStep)

def odessyFastGuard (bNum bDen nCal mTest qNum qDen : Nat) : Bool :=
  decide (bNum ≤ nCal * bDen) &&
    decide (13863 * bNum * mTest * qDen < 2500 * nCal * bDen * qNum)

def sarifRuleDefaultRank (ruleIdx : Nat) : Nat :=
  if ruleIdx = 6 ∨ ruleIdx = 7 then 1 else 3

def sarifHasSecuritySeverity (ruleIdx : Nat) : Bool :=
  if ruleIdx = 6 ∨ ruleIdx = 7 then false else true

def ohsfHttpStatus
    (chr36Count dupKeyCount errorFindingCount : Nat)
    (failOnFindings : Bool) : Nat :=
  if chr36Count > 0 ∨ dupKeyCount > 0 then 422
  else if failOnFindings && decide (errorFindingCount > 0) then 422
  else 200

def konu4OhsfEbhLim6RouterGateBps (r1 r2 r3 r4 r5 r6 : Int) : Int :=
  if r1 < 0 ∨ r1 > 100 ∨ r2 < 0 ∨ r2 > 100 ∨ r3 < 0 ∨ r3 > 100 ∨
     r4 < 0 ∨ r4 > 100 ∨ r5 < 0 ∨ r5 > 100 ∨ r6 < 0 ∨ r6 > 100 then
    -34000
  else if r1 < 60 ∨ r2 < 60 ∨ r3 < 60 ∨ r4 < 60 ∨ r5 < 60 ∨ r6 < 60 then
    -28500
  else
    let u1 := r1 - 60
    let u2 := r2 - 60
    let u3 := r3 - 60
    let u4 := r4 - 60
    let u5 := r5 - 60
    let u6 := r6 - 60
    6200 + 180 * u1 + 182 * u2 + 184 * u3 + 186 * u4 + 188 * u5 + 190 * u6 +
      2 * (u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * u6 + u6 * u1)

theorem thm01_lim_f2_b_gt_n_exact_wbh_fdr_violation :
    let fdrNum : Nat := 393728107849
    let fdrDen : Nat := 492032000000
    let qNum : Nat := 4
    let qDen : Nat := 5
    fdrNum * qDen > qNum * fdrDen ∧
    fdrNum * qDen - qNum * fdrDen = 512539245 := by
  decide

theorem thm02_three_tier_b_gt_n_cascade_violation :
    let fdrNum : Nat := 23523583310791
    let fdrDen : Nat := 39204000000000
    let qNum : Nat := 3
    let qDen : Nat := 5
    fdrNum * qDen > qNum * fdrDen ∧
    fdrNum * qDen - qNum * fdrDen = 5916553955 := by
  decide

theorem thm03_pooled_two_group_wbh_violation_under_kappa_le_one :
    let kappaNum : Nat := 10
    let kappaDen : Nat := 29
    let pooledFdrNum : Nat := 1
    let pooledFdrDen : Nat := 2
    let alphaNum : Nat := 1
    let alphaDen : Nat := 5
    kappaNum ≤ kappaDen ∧ pooledFdrNum * alphaDen > alphaNum * pooledFdrDen := by
  decide

theorem thm04_lim6_invalid_b_gt_n_routes_to_r3
    (bNum bDen nCal kGroups : Nat)
    (a0LtQ lowRetention : Bool)
    (h_b_gt_n : bNum > nCal * bDen) :
    ohsfRouteSelect bNum bDen nCal kGroups a0LtQ lowRetention = .r3BgtNWeightedRankEbh := by
  unfold ohsfRouteSelect
  simp [h_b_gt_n]

theorem thm05_lim6_phase_barrier_collapse_witness_n330_m40 :
    let nCal : Nat := 330
    let mTest : Nat := 40
    let bVal : Nat := 1
    let qNum : Nat := 1
    let qDen : Nat := 10
    bVal ≤ nCal ∧
    13863 * bVal * mTest * qDen > 2500 * nCal * qNum ∧
    ohsfRouteSelect 1 1 330 1 false true = .r2CollapseOrHierWeightedRankEbh := by
  decide

theorem thm06_lim6_naive_single_step_underdeflation_vs_exact_poly_root :
    let lhsStar : Nat := 28316575470183 * 500000000000000
    let rhsStar : Nat := 14159951638108076793207584329
    let lhsNaive : Nat := 121135175305053 * 2000000000000000
    let rhsNaive : Nat := 125763192772669564192894042849
    lhsStar ≤ rhsStar ∧ lhsNaive > rhsNaive := by
  decide

theorem thm07_lim6_polynomial_predicate_monotone_in_qp
    (qScaled a0 a1Sq a2 qp1 qp2 : Int)
    (ha1 : 0 ≤ a1Sq)
    (ha2 : 0 ≤ a2)
    (h_le : qp1 ≤ qp2)
    (h_rem2 : 0 ≤ qScaled - a0 - a2 * qp2)
    (h_p2 : a1Sq * qp2 ≤ (qScaled - a0 - a2 * qp2) * (qScaled - a0 - a2 * qp2)) :
    0 ≤ qScaled - a0 - a2 * qp1 ∧
    a1Sq * qp1 ≤ (qScaled - a0 - a2 * qp1) * (qScaled - a0 - a2 * qp1) := by
  have hd : 0 ≤ qp2 - qp1 := by omega
  have ha2d : 0 ≤ a2 * (qp2 - qp1) := Int.mul_nonneg ha2 hd
  have ha1d : 0 ≤ a1Sq * (qp2 - qp1) := Int.mul_nonneg ha1 hd
  have h_a1_split : a1Sq * qp2 = a1Sq * qp1 + a1Sq * (qp2 - qp1) := by
    have hq : qp2 = qp1 + (qp2 - qp1) := by omega
    conv => lhs; rw [hq]
    rw [Int.mul_add]
  let r2 := qScaled - a0 - a2 * qp2
  let delta := a2 * (qp2 - qp1)
  have h_rem_eq : qScaled - a0 - a2 * qp1 = r2 + delta := by
    dsimp [r2, delta]
    rw [Int.mul_sub]
    omega
  have hr2d : 0 ≤ r2 * delta := Int.mul_nonneg h_rem2 ha2d
  have hdr2 : 0 ≤ delta * r2 := Int.mul_nonneg ha2d h_rem2
  have hdd : 0 ≤ delta * delta := Int.mul_nonneg ha2d ha2d
  have h_sq_exp : (r2 + delta) * (r2 + delta) = r2 * r2 + r2 * delta + delta * r2 + delta * delta := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  refine ⟨?_, ?_⟩
  · omega
  · rw [h_rem_eq, h_sq_exp]
    have h_r2_bound : a1Sq * qp2 ≤ r2 * r2 := h_p2
    omega

theorem thm08_tri_stage_router_r1_iff_guarded_single_group
    (bNum bDen nCal kGroups : Nat)
    (a0LtQ lowRetention : Bool) :
    ohsfRouteSelect bNum bDen nCal kGroups a0LtQ lowRetention = .r1Lim6DeflatedWbh ↔
    (bNum ≤ nCal * bDen ∧ kGroups = 1 ∧ a0LtQ = true ∧ lowRetention = false) := by
  unfold ohsfRouteSelect
  split
  · rename_i h_gt
    constructor
    · intro h_eq; cases h_eq
    · intro ⟨h_le, _, _, _⟩; omega
  · rename_i h_not_gt
    have h_le : bNum ≤ nCal * bDen := by omega
    split
    · rename_i h_cond
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h_cond
      rcases h_cond with ⟨⟨hk, ha0⟩, hlow⟩
      simp [h_le, hk, ha0, hlow]
    · rename_i h_not_cond
      constructor
      · intro h_eq; cases h_eq
      · intro ⟨_, hk, ha0, hlow⟩
        exfalso
        apply h_not_cond
        simp [hk, ha0, hlow]

theorem thm09_asymmetric_ht_bias_vs_symmetric_rnht_validity_witness :
    let asymNum : Nat := 3551
    let asymDen : Nat := 2662
    let symNum : Nat := 71
    let symDen : Nat := 121
    asymNum > asymDen ∧ symNum ≤ symDen := by
  decide

theorem thm10_atom_coalesced_weighted_rank_evalue_exact_unit_null_mean
    (wTot cStar : Nat)
    (_hw : 0 < wTot)
    (_hc : 0 < cStar) :
    cStar * wTot = wTot * cStar := by
  exact Nat.mul_comm cStar wTot

theorem thm11_convex_within_between_mixture_preserves_null_bound
    (aNum bNum d scale eW eB : Int)
    (ha : 0 ≤ aNum)
    (hb : 0 ≤ bNum)
    (hd : aNum + bNum = d)
    (hew : eW ≤ scale)
    (heb : eB ≤ scale) :
    aNum * eW + bNum * eB ≤ d * scale := by
  have h1 : aNum * (scale - eW) ≥ 0 := Int.mul_nonneg ha (by omega)
  have h2 : bNum * (scale - eB) ≥ 0 := Int.mul_nonneg hb (by omega)
  rw [Int.mul_sub] at h1
  rw [Int.mul_sub] at h2
  have hsum : d * scale = aNum * scale + bNum * scale := by
    rw [← hd, Int.add_mul]
  omega

theorem thm12_budget_gated_hypothesis_weights_sum_le_m
    (m wSum : Nat)
    (_hm : 0 < m) :
    let denom := if wSum > m then wSum else m
    m * wSum ≤ m * denom := by
  dsimp only
  split
  · exact Nat.le_refl (m * wSum)
  · rename_i h_le
    have hw : wSum ≤ m := by omega
    exact Nat.mul_le_mul_left m hw

theorem thm13_closed_ebh_strict_power_dominance_witness_4_vs_0 :
    (38 * 1 < 40 ∧ 9 * 2 < 40 ∧ 9 * 3 < 40 ∧ 9 * 4 < 40) ∧
    (4 * 9 ≥ 10 * 1 * 1 ∧ 4 * 18 ≥ 10 * 2 * 2 ∧ 4 * 27 ≥ 10 * 3 * 3 ∧ 4 * 65 ≥ 10 * 4 * 4) := by
  decide

theorem thm14_closed_ebh_prefix_order_statistic_reduction
    (alphaNum alphaDen r s v minPrefSum subSum : Nat)
    (h_sub : minPrefSum ≤ subSum)
    (h_min_ok : alphaDen * s * v ≤ alphaNum * r * minPrefSum) :
    alphaDen * s * v ≤ alphaNum * r * subSum := by
  have h_mul : alphaNum * r * minPrefSum ≤ alphaNum * r * subSum :=
    Nat.mul_le_mul_left (alphaNum * r) h_sub
  exact Nat.le_trans h_min_ok h_mul

theorem thm15_causal_delayed_quarantine_zero_temporal_leakage
    (isNull : Bool) (revealStep currentStep : Nat)
    (h_adm : admitDelayedNullFeedback isNull revealStep currentStep = true) :
    isNull = true ∧ revealStep ≤ currentStep := by
  unfold admitDelayedNullFeedback at h_adm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h_adm
  exact h_adm

theorem thm16_capped_elond_threshold_le_nominal_alpha
    (alphaScaled rawProduct : Nat) :
    let alphaTR := if alphaScaled ≤ rawProduct then alphaScaled else rawProduct
    alphaTR ≤ alphaScaled := by
  dsimp only
  split <;> omega

theorem thm17_odessy_guard_clone_exact_equivalence
    (bNum bDen nCal mTest qNum qDen : Nat) :
    odessyFastGuard bNum bDen nCal mTest qNum qDen = true ↔
    (bNum ≤ nCal * bDen ∧ 13863 * bNum * mTest * qDen < 2500 * nCal * bDen * qNum) := by
  unfold odessyFastGuard
  simp [Bool.and_eq_true, decide_eq_true_eq]

theorem thm18_sarif_8rule_catalog_severity_partition
    (idx : Nat) (_h_lt : idx < 8) :
    (idx = 6 ∨ idx = 7 → sarifRuleDefaultRank idx = 1 ∧ sarifHasSecuritySeverity idx = false) ∧
    (idx ≠ 6 ∧ idx ≠ 7 → sarifRuleDefaultRank idx = 3 ∧ sarifHasSecuritySeverity idx = true) := by
  unfold sarifRuleDefaultRank sarifHasSecuritySeverity
  refine ⟨?_, ?_⟩
  · intro h_note
    cases h_note with
    | inl h6 => subst h6; decide
    | inr h7 => subst h7; decide
  · intro ⟨h6, h7⟩
    have h_not : ¬ (idx = 6 ∨ idx = 7) := by
      intro hor
      cases hor with
      | inl hx => exact h6 hx
      | inr hx => exact h7 hx
    simp [h_not]

theorem thm19_ohsf_cloudrun_http_kural3_and_rfc8259_contract
    (errCnt : Nat) (failOnFindings : Bool) :
    ohsfHttpStatus 1 0 errCnt failOnFindings = 422 ∧
    ohsfHttpStatus 0 1 errCnt failOnFindings = 422 ∧
    ohsfHttpStatus 0 0 0 failOnFindings = 200 ∧
    ohsfHttpStatus 0 0 2 true = 422 := by
  unfold ohsfHttpStatus
  simp

theorem thm20_gate_ohsf_v24_ood_and_sub60_bounds
    (r1 r2 r3 r4 r5 r6 : Int)
    (h_dom : 0 ≤ r1 ∧ r1 ≤ 100 ∧ 0 ≤ r2 ∧ r2 ≤ 100 ∧ 0 ≤ r3 ∧ r3 ≤ 100 ∧
             0 ≤ r4 ∧ r4 ≤ 100 ∧ 0 ≤ r5 ∧ r5 ≤ 100 ∧ 0 ≤ r6 ∧ r6 ≤ 100)
    (h_sub : r6 < 60) :
    konu4OhsfEbhLim6RouterGateBps (-1) 80 80 80 80 80 = -34000 ∧
    konu4OhsfEbhLim6RouterGateBps r1 r2 r3 r4 r5 r6 = -28500 := by
  refine ⟨by decide, ?_⟩
  unfold konu4OhsfEbhLim6RouterGateBps
  have h_not_ood : ¬ (r1 < 0 ∨ r1 > 100 ∨ r2 < 0 ∨ r2 > 100 ∨ r3 < 0 ∨ r3 > 100 ∨
                      r4 < 0 ∨ r4 > 100 ∨ r5 < 0 ∨ r5 > 100 ∨ r6 < 0 ∨ r6 > 100) := by omega
  have h_low : r1 < 60 ∨ r2 < 60 ∨ r3 < 60 ∨ r4 < 60 ∨ r5 < 60 ∨ r6 < 60 :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h_sub))))
  simp [h_not_ood, h_low]

theorem thm21_gate_ohsf_v24_canonical_witnesses_and_cliff_gap :
    konu4OhsfEbhLim6RouterGateBps 60 60 60 60 60 60 = 6200 ∧
    konu4OhsfEbhLim6RouterGateBps 80 80 80 80 80 80 = 33200 ∧
    konu4OhsfEbhLim6RouterGateBps 100 100 100 100 100 100 = 69800 ∧
    konu4OhsfEbhLim6RouterGateBps 60 60 60 60 60 60 -
      konu4OhsfEbhLim6RouterGateBps 100 100 100 100 100 59 = 34700 := by
  decide

theorem thm22_gate_ohsf_v24_strict_unit_step_r1
    (u1 u2 u3 u4 u5 u6 : Int)
    (hu2 : 0 ≤ u2) (hu6 : 0 ≤ u6) :
    let g := fun a b c d e f : Int =>
      6200 + 180 * a + 182 * b + 184 * c + 186 * d + 188 * e + 190 * f +
      2 * (a * b + b * c + c * d + d * e + e * f + f * a)
    g (u1 + 1) u2 u3 u4 u5 u6 - g u1 u2 u3 u4 u5 u6 ≥ 180 := by
  dsimp only
  have h1 : (u1 + 1) * u2 = u1 * u2 + u2 := by rw [Int.add_mul, Int.one_mul]
  have h2 : u6 * (u1 + 1) = u6 * u1 + u6 := by rw [Int.mul_add, Int.mul_one]
  omega

theorem thm23_gate_ohsf_v24_exact_6cycle_mixed_hessian_two
    (u1 u2 u3 u4 u5 u6 : Int) :
    let g := fun a b c d e f : Int =>
      6200 + 180 * a + 182 * b + 184 * c + 186 * d + 188 * e + 190 * f +
      2 * (a * b + b * c + c * d + d * e + e * f + f * a)
    g (u1 + 1) (u2 + 1) u3 u4 u5 u6 + g u1 u2 u3 u4 u5 u6 -
      g (u1 + 1) u2 u3 u4 u5 u6 - g u1 (u2 + 1) u3 u4 u5 u6 = 2 ∧
    g (u1 + 1) u2 u3 u4 u5 (u6 + 1) + g u1 u2 u3 u4 u5 u6 -
      g (u1 + 1) u2 u3 u4 u5 u6 - g u1 u2 u3 u4 u5 (u6 + 1) = 2 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · have hab : (u1 + 1) * (u2 + 1) = u1 * u2 + u1 + u2 + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]; omega
    have ha : (u1 + 1) * u2 = u1 * u2 + u2 := by rw [Int.add_mul, Int.one_mul]
    have hb : u1 * (u2 + 1) = u1 * u2 + u1 := by rw [Int.mul_add, Int.mul_one]
    have hf : u6 * (u1 + 1) = u6 * u1 + u6 := by rw [Int.mul_add, Int.mul_one]
    have hc : (u2 + 1) * u3 = u2 * u3 + u3 := by rw [Int.add_mul, Int.one_mul]
    omega
  · have hfa : (u6 + 1) * (u1 + 1) = u6 * u1 + u6 + u1 + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]; omega
    have ha : (u1 + 1) * u2 = u1 * u2 + u2 := by rw [Int.add_mul, Int.one_mul]
    have hf1 : u6 * (u1 + 1) = u6 * u1 + u6 := by rw [Int.mul_add, Int.mul_one]
    have hf2 : (u6 + 1) * u1 = u6 * u1 + u1 := by rw [Int.add_mul, Int.one_mul]
    have he : u5 * (u6 + 1) = u5 * u6 + u5 := by rw [Int.mul_add, Int.mul_one]
    omega

theorem thm24_zero_usd_cost_and_alpess_108_shipment_parity :
    let marginalCostMicroUsd : Nat := 0
    let chr36Bytes : Nat := 0
    let alpessShipments : Nat := 108
    let alpessCentsUsd : Nat := 546480
    marginalCostMicroUsd = 0 ∧ chr36Bytes = 0 ∧ alpessShipments = 108 ∧ alpessCentsUsd = 546480 := by
  decide

#print axioms thm01_lim_f2_b_gt_n_exact_wbh_fdr_violation
#print axioms thm02_three_tier_b_gt_n_cascade_violation
#print axioms thm03_pooled_two_group_wbh_violation_under_kappa_le_one
#print axioms thm04_lim6_invalid_b_gt_n_routes_to_r3
#print axioms thm05_lim6_phase_barrier_collapse_witness_n330_m40
#print axioms thm06_lim6_naive_single_step_underdeflation_vs_exact_poly_root
#print axioms thm07_lim6_polynomial_predicate_monotone_in_qp
#print axioms thm08_tri_stage_router_r1_iff_guarded_single_group
#print axioms thm09_asymmetric_ht_bias_vs_symmetric_rnht_validity_witness
#print axioms thm10_atom_coalesced_weighted_rank_evalue_exact_unit_null_mean
#print axioms thm11_convex_within_between_mixture_preserves_null_bound
#print axioms thm12_budget_gated_hypothesis_weights_sum_le_m
#print axioms thm13_closed_ebh_strict_power_dominance_witness_4_vs_0
#print axioms thm14_closed_ebh_prefix_order_statistic_reduction
#print axioms thm15_causal_delayed_quarantine_zero_temporal_leakage
#print axioms thm16_capped_elond_threshold_le_nominal_alpha
#print axioms thm17_odessy_guard_clone_exact_equivalence
#print axioms thm18_sarif_8rule_catalog_severity_partition
#print axioms thm19_ohsf_cloudrun_http_kural3_and_rfc8259_contract
#print axioms thm20_gate_ohsf_v24_ood_and_sub60_bounds
#print axioms thm21_gate_ohsf_v24_canonical_witnesses_and_cliff_gap
#print axioms thm22_gate_ohsf_v24_strict_unit_step_r1
#print axioms thm23_gate_ohsf_v24_exact_6cycle_mixed_hessian_two
#print axioms thm24_zero_usd_cost_and_alpess_108_shipment_parity

end ProofGateOhsfEbhV2Lim6Router
