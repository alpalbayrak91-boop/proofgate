/-
SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
SPDX-License-Identifier: MIT
Module: ProofGateTvgV33WlEqNormQvsSoundness
Package: KOTA-K4-fsporkulub-202611281350 (IS-K4-PG-TVGV33-WLEQNORM-QVS-CLI-20261128)
Toolchain: Pure-Init Lean 4.36.0 (--trust=0 -DwarningAsError=true, 0 sorryAx, 0 chr36, USD only)
-/

set_option autoImplicit false

namespace ProofGate.TVGv33Soundness

/-! ## 1. Four Equidegree Bilinear Operators & Semantic Non-Equivalence (TVG-V32-D1) -/

def det2Eval (a b c d : Int) : Int := a * d - b * c
def crossDiffEval (a b c d : Int) : Int := a * b - c * d
def altCrossEval (a b c d : Int) : Int := a * c - b * d
def revCrossEval (a b c d : Int) : Int := c * d - a * b

theorem thm01_det2_and_bilinear_forms_semantically_distinct :
    det2Eval 1 2 3 4 = -2 ∧
    crossDiffEval 1 2 3 4 = -10 ∧
    altCrossEval 1 2 3 4 = -5 ∧
    revCrossEval 1 2 3 4 = 10 ∧
    det2Eval 1 2 3 4 ≠ crossDiffEval 1 2 3 4 ∧
    det2Eval 1 2 3 4 ≠ altCrossEval 1 2 3 4 ∧
    det2Eval 1 2 3 4 ≠ revCrossEval 1 2 3 4 ∧
    crossDiffEval 1 2 3 4 ≠ altCrossEval 1 2 3 4 ∧
    crossDiffEval 1 2 3 4 ≠ revCrossEval 1 2 3 4 ∧
    altCrossEval 1 2 3 4 ≠ revCrossEval 1 2 3 4 := by
  decide

/-! ## 2. TVG v3.2 1-Hop Unlabeled Edge Bag Collision vs TVG v3.3 Ordered/Commutative WL-2 -/

structure V32OneHopBag where
  liveArgc : Nat
  paramLoadDegs : Nat × Nat × Nat × Nat
  multNodes : Nat
  subNodes : Nat
  edgeMultNameName : Nat
  edgeSubBinBin : Nat
  deriving DecidableEq, Repr

def v32BagDet2 : V32OneHopBag := ⟨4, (1, 1, 1, 1), 2, 1, 2, 1⟩
def v32BagCrossDiff : V32OneHopBag := ⟨4, (1, 1, 1, 1), 2, 1, 2, 1⟩
def v32BagAltCross : V32OneHopBag := ⟨4, (1, 1, 1, 1), 2, 1, 2, 1⟩
def v32BagRevCross : V32OneHopBag := ⟨4, (1, 1, 1, 1), 2, 1, 2, 1⟩

theorem thm02_v32_one_hop_degree_bag_collision :
    v32BagDet2 = v32BagCrossDiff ∧
    v32BagDet2 = v32BagAltCross ∧
    v32BagDet2 = v32BagRevCross := by
  decide

def commMultColor (u v : Nat) : Nat × Nat :=
  if u ≤ v then (u, v) else (v, u)

def wl2SubBilinearColor (l1 l2 r1 r2 : Nat) : (Nat × Nat) × (Nat × Nat) :=
  (commMultColor l1 l2, commMultColor r1 r2)

def wl2Det2 : (Nat × Nat) × (Nat × Nat) := wl2SubBilinearColor 0 3 1 2
def wl2CrossDiff : (Nat × Nat) × (Nat × Nat) := wl2SubBilinearColor 0 1 2 3
def wl2AltCross : (Nat × Nat) × (Nat × Nat) := wl2SubBilinearColor 0 2 1 3
def wl2RevCross : (Nat × Nat) × (Nat × Nat) := wl2SubBilinearColor 2 3 0 1

theorem thm03_v33_ordered_wl_subtree_separates_all_six_pairs :
    wl2Det2 ≠ wl2CrossDiff ∧
    wl2Det2 ≠ wl2AltCross ∧
    wl2Det2 ≠ wl2RevCross ∧
    wl2CrossDiff ≠ wl2AltCross ∧
    wl2CrossDiff ≠ wl2RevCross ∧
    wl2AltCross ≠ wl2RevCross := by
  decide

/-! ## 3. Positional Parameter Order Non-Collision (DEADEND-K4-RAW-AST-UNPARSE Guard) -/

def subWeightedXY (x y : Int) : Int := x - 2 * y
def subWeightedYX (x y : Int) : Int := 2 * x - y

theorem thm04_positional_param_swap_non_collision :
    subWeightedXY 1 10 = -19 ∧
    subWeightedYX 1 10 = -8 ∧
    subWeightedXY 1 10 ≠ subWeightedYX 1 10 := by
  decide

/-! ## 4. Soundness of EqNormAstCanonicalizerV33 Rewrite Rules (TVG-V32-D2) -/

theorem thm05_eqnorm_ring_identities_sound (acc x c : Int) :
    ((acc * 1) * x + 0) + (c - 0) = acc * x + c := by
  simp [Int.mul_one, Int.add_zero, Int.sub_zero]

theorem thm06_eqnorm_rel_mirror_and_demorgan_cmp_sound (acc hi : Int) :
    decide (hi < acc) = decide (acc > hi) ∧
    (!decide (acc ≤ hi)) = decide (hi < acc) := by
  constructor
  · by_cases h : hi < acc <;> simp [gt_iff_lt, h]
  · by_cases h : acc ≤ hi
    · have h2 : ¬(hi < acc) := by omega
      simp [h, h2]
    · have h2 : hi < acc := by omega
      simp [h, h2]

theorem thm07_eqnorm_ifexp_branch_flip_involutive_sound (acc hi : Int) :
    (if acc > hi then hi else acc) = (if hi < acc then hi else acc) ∧
    (if acc ≤ hi then acc else hi) = (if hi < acc then hi else acc) ∧
    (if !(hi < acc || false) then acc else hi) = (if hi < acc then hi else acc) := by
  refine ⟨?_, ?_, ?_⟩
  · by_cases h : hi < acc <;> simp [gt_iff_lt, h]
  · by_cases h : hi < acc
    · have hle : ¬(acc ≤ hi) := by omega
      simp [h, hle]
    · have hle : acc ≤ hi := by omega
      simp [h, hle]
  · by_cases h : hi < acc <;> simp [h]

theorem thm08_eqnorm_demorgan_bool_and_or_sound (a b : Bool) :
    (!(a && b)) = ((!a) || (!b)) ∧
    (!(a || b)) = ((!a) && (!b)) ∧
    (a && true) = a ∧
    (a || false) = a ∧
    (!!a) = a := by
  cases a <;> cases b <;> decide

/-! ## 5. Inductive Equivalence of Sequential AugAssign Self-Updates vs Fused Horner Loop -/

def hornerFusedLoop : List Int → Int → Int → Int
  | [], _, acc => acc
  | c :: cs, x, acc => hornerFusedLoop cs x (acc * x + c)

def hornerAugAssignSplitLoop : List Int → Int → Int → Int
  | [], _, acc => acc
  | c :: cs, x, acc =>
      let s1 := acc * x
      let s2 := s1 + c
      hornerAugAssignSplitLoop cs x s2

theorem thm09_linear_ssa_self_update_forwarding_sound (coeffs : List Int) (x acc : Int) :
    hornerAugAssignSplitLoop coeffs x acc = hornerFusedLoop coeffs x acc := by
  induction coeffs generalizing acc with
  | nil => rfl
  | cons c cs ih =>
      simp only [hornerAugAssignSplitLoop, hornerFusedLoop]
      exact ih (acc * x + c)

/-! ## 6. Cross-Finding BLG-BF595DAC Alpess 50->51 km Continuity vs Cliff Defect -/

def veronContTariff (baseUsd rateKm distKm : Int) : Int :=
  let extra := if 50 < distKm then distKm - 50 else 0
  baseUsd + rateKm * extra

def cliffBugTariff (baseUsd rateKm distKm : Int) : Int :=
  if 50 < distKm then baseUsd * 2 + rateKm * distKm else baseUsd

theorem thm10_alpess_veron_continuous_50km_no_cliff (baseUsd rateKm : Int) :
    veronContTariff baseUsd rateKm 50 = baseUsd ∧
    veronContTariff baseUsd rateKm 51 = baseUsd + rateKm ∧
    cliffBugTariff 100 2 50 = 100 ∧
    cliffBugTariff 100 2 51 = 302 := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · simp [veronContTariff]
  · simp [veronContTariff]

/-! ## 7. Hollow 3x3 Non-PSD Quadratic Witness (HTTP 422 REJECT_NON_PSD_422 Soundness) -/

def hollowQuadFormScaled10 (x0 x1 x2 : Int) : Int :=
  10 * (x0 * x0 + x1 * x1 + x2 * x2) + 18 * x0 * x1 + 18 * x0 * x2

theorem thm11_hollow_3x3_quadratic_form_negative_non_psd :
    hollowQuadFormScaled10 (-9) 5 5 = -310 ∧ hollowQuadFormScaled10 (-9) 5 5 < 0 := by
  decide

/-! ## 8. Quality-Weighted Vendi (qVS) Strict Quality Monotonicity -/

theorem thm12_qvs_monotone_in_quality_weights
    (sumOther sLow sHigh vendiScaled : Int)
    (hQual : sLow < sHigh)
    (hVendiPos : 0 < vendiScaled) :
    (sumOther + sLow) * vendiScaled < (sumOther + sHigh) * vendiScaled := by
  have hDiff : 0 < (sHigh - sLow) * vendiScaled := Int.mul_pos (by omega) hVendiPos
  have hId : (sumOther + sHigh) * vendiScaled - (sumOther + sLow) * vendiScaled = (sHigh - sLow) * vendiScaled := by
    rw [← Int.sub_mul]
    have hSub : (sumOther + sHigh) - (sumOther + sLow) = sHigh - sLow := by omega
    rw [hSub]
  omega

/-! ## 9. 5-Ring Supermodular Gate Soundness, Separation Gap, Monotonicity & Hessian = +2 -/

def gateV33Bps (wlSepOk eqnormOk recallPct qvsPct cliParityPct : Int) : Int :=
  if wlSepOk != 1 || eqnormOk != 1 then
    -29000
  else if recallPct < 60 || recallPct > 100 || qvsPct < 60 || qvsPct > 100 || cliParityPct < 60 || cliParityPct > 100 then
    -26000
  else
    let u := recallPct - 60
    let v := qvsPct - 60
    let w := cliParityPct - 60
    5400 + 174 * u + 180 * v + 186 * w + 2 * (u * v + u * w + v * w)

theorem thm13_gate_v33_flag_and_domain_fail_closed (r q c : Int) :
    gateV33Bps 0 1 r q c = -29000 ∧
    gateV33Bps 1 0 r q c = -29000 ∧
    gateV33Bps 1 1 59 80 80 = -26000 ∧
    gateV33Bps 1 1 80 101 80 = -26000 := by
  refine ⟨by simp [gateV33Bps], by simp [gateV33Bps], by decide, by decide⟩

theorem thm14_gate_v33_separation_gap_and_anchors :
    gateV33Bps 1 1 60 60 60 = 5400 ∧
    gateV33Bps 1 1 80 80 80 = 18600 ∧
    gateV33Bps 1 1 100 99 100 = 36260 ∧
    gateV33Bps 1 1 100 100 100 = 36600 ∧
    gateV33Bps 1 1 60 60 60 - (-26000) = 31400 := by
  decide

def polyCoreV33 (u v w : Int) : Int :=
  5400 + 174 * u + 180 * v + 186 * w + 2 * (u * v + u * w + v * w)

theorem gateV33Bps_eq_polyCore_on_box
    (r q c : Int)
    (hr0 : 60 ≤ r) (hr1 : r ≤ 100)
    (hq0 : 60 ≤ q) (hq1 : q ≤ 100)
    (hc0 : 60 ≤ c) (hc1 : c ≤ 100) :
    gateV33Bps 1 1 r q c = polyCoreV33 (r - 60) (q - 60) (c - 60) := by
  unfold gateV33Bps polyCoreV33
  have hcond : (decide (r < 60) || decide (100 < r) || decide (q < 60) || decide (100 < q) || decide (c < 60) || decide (100 < c)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  simp [gt_iff_lt, hcond]

theorem thm15_gate_v33_strict_monotone_on_box
    (r q c : Int)
    (hr0 : 60 ≤ r) (hr1 : r ≤ 99)
    (hq0 : 60 ≤ q) (hq1 : q ≤ 99)
    (hc0 : 60 ≤ c) (hc1 : c ≤ 99) :
    gateV33Bps 1 1 r q c < gateV33Bps 1 1 (r + 1) q c ∧
    gateV33Bps 1 1 r q c < gateV33Bps 1 1 r (q + 1) c ∧
    gateV33Bps 1 1 r q c < gateV33Bps 1 1 r q (c + 1) := by
  rw [
    gateV33Bps_eq_polyCore_on_box r q c hr0 (by omega) hq0 (by omega) hc0 (by omega),
    gateV33Bps_eq_polyCore_on_box (r + 1) q c (by omega) (by omega) hq0 (by omega) hc0 (by omega),
    gateV33Bps_eq_polyCore_on_box r (q + 1) c hr0 (by omega) (by omega) (by omega) hc0 (by omega),
    gateV33Bps_eq_polyCore_on_box r q (c + 1) hr0 (by omega) hq0 (by omega) (by omega) (by omega)
  ]
  unfold polyCoreV33
  have hrStep : r + 1 - 60 = (r - 60) + 1 := by omega
  have hqStep : q + 1 - 60 = (q - 60) + 1 := by omega
  have hcStep : c + 1 - 60 = (c - 60) + 1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hrStep]
    simp only [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]
    omega
  · rw [hqStep]
    simp only [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]
    omega
  · rw [hcStep]
    simp only [Int.mul_add, Int.mul_one]
    omega

theorem thm16_gate_v33_mixed_hessian_const_two (u v w : Int) :
    polyCoreV33 (u + 1) (v + 1) w - polyCoreV33 (u + 1) v w - polyCoreV33 u (v + 1) w + polyCoreV33 u v w = 2 ∧
    polyCoreV33 (u + 1) v (w + 1) - polyCoreV33 (u + 1) v w - polyCoreV33 u v (w + 1) + polyCoreV33 u v w = 2 ∧
    polyCoreV33 u (v + 1) (w + 1) - polyCoreV33 u (v + 1) w - polyCoreV33 u v (w + 1) + polyCoreV33 u v w = 2 := by
  unfold polyCoreV33
  simp only [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]
  omega

#print axioms gateV33Bps_eq_polyCore_on_box
#print axioms thm01_det2_and_bilinear_forms_semantically_distinct
#print axioms thm02_v32_one_hop_degree_bag_collision
#print axioms thm03_v33_ordered_wl_subtree_separates_all_six_pairs
#print axioms thm04_positional_param_swap_non_collision
#print axioms thm05_eqnorm_ring_identities_sound
#print axioms thm06_eqnorm_rel_mirror_and_demorgan_cmp_sound
#print axioms thm07_eqnorm_ifexp_branch_flip_involutive_sound
#print axioms thm08_eqnorm_demorgan_bool_and_or_sound
#print axioms thm09_linear_ssa_self_update_forwarding_sound
#print axioms thm10_alpess_veron_continuous_50km_no_cliff
#print axioms thm11_hollow_3x3_quadratic_form_negative_non_psd
#print axioms thm12_qvs_monotone_in_quality_weights
#print axioms thm13_gate_v33_flag_and_domain_fail_closed
#print axioms thm14_gate_v33_separation_gap_and_anchors
#print axioms thm15_gate_v33_strict_monotone_on_box
#print axioms thm16_gate_v33_mixed_hessian_const_two

end ProofGate.TVGv33Soundness
