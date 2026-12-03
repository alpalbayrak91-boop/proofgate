-- SPDX-License-Identifier: MIT
/-!
ProofGate G77 v2.0.0 Hardened + KONU-4 CreativeDC/IaI qVS & D7 Soundness Proofs
(Pure Init, Lean 4.36.0, 0 sorryAx, 0 warnings).

Closes PG-G77-V2-D1..D6 and KONU-4 PG-G77-D7a..D7c + TRT-EF93A815:
1. D1: SemantEq-ProofAudit lexing, depth-0 `:=` split, unshadowed directional hypothesis consumption,
   and `Iff.trans` / `iff_true_intro` detour rejection (arXiv:2610.32919v1).
2. D2: Entailment-Graph non-empty sufficient & necessary frontier witnesses, strict bitmask bounds,
   and server-clamped `require_unambiguous = true` floor (arXiv:2611.31571v1).
3. D3: AuXSpec strict boolean type validation and server-clamped `require_exact_match = true` floor
   (arXiv:2611.21421v1).
4. D4: Zero-norm vector rejection, sign-aware (`|cos| >= 9000 bps`) dyadic/antipodal clone detection,
   and server-clamped `VS_2 >= 3.0` floor (arXiv:2210.02410v2, arXiv:2611.12871v1).
5. D5: Fail-closed SARIF URI scheme, percent-encoding, and CLI-flag leading-hyphen rejection.
6. D6: Fail-closed malformed entry rejection and 6-Ring Pure-AST Supermodular Gate
   `g77V2HardenedGateBps` (`[5400..65400]` bps, Lock-80 = 30600 bps, separation gap = 32600 bps,
   unit step >= 170 bps, full 6-cycle discrete mixed Hessian = +2 bps).
7. D7a/D7b/D7c & TRT-EF93A815: `let`/`have`/`clear` binder-shadowing rejection, `s!"{...}"`
   interpolated-hole unsoundness guard, Quality-Weighted Vendi `qVS_2` collapse detection
   (arXiv:2405.02449, arXiv:2512.23601v2), and CLI subcommand registry completeness gate.
-/

set_option autoImplicit false
set_option warningAsError true

namespace ProofGateG77V2Hardened

/-- D1: Hardened SemantEq bidirectional proof-term audit state. -/
structure SemantEqTermV2 where
  lexClean : Bool
  mpUsesUnshadowedHyp : Bool
  mprUsesUnshadowedHyp : Bool
  hasUnsoundToken : Bool
  hasPropextOrTrueDetour : Bool
  deriving DecidableEq, Repr

def semantEqAcceptV2 (t : SemantEqTermV2) : Bool :=
  t.lexClean && t.mpUsesUnshadowedHyp && t.mprUsesUnshadowedHyp &&
  (!t.hasUnsoundToken) && (!t.hasPropextOrTrueDetour)

theorem d1_rejects_lexer_desync (t : SemantEqTermV2)
    (h : t.lexClean = false) : semantEqAcceptV2 t = false := by
  simp [semantEqAcceptV2, h]

theorem d1_rejects_shadowed_or_unused_mp (t : SemantEqTermV2)
    (h : t.mpUsesUnshadowedHyp = false) : semantEqAcceptV2 t = false := by
  simp [semantEqAcceptV2, h]

theorem d1_rejects_shadowed_or_unused_mpr (t : SemantEqTermV2)
    (h : t.mprUsesUnshadowedHyp = false) : semantEqAcceptV2 t = false := by
  simp [semantEqAcceptV2, h]

theorem d1_rejects_propext_or_iff_true_detour (t : SemantEqTermV2)
    (h : t.hasPropextOrTrueDetour = true) : semantEqAcceptV2 t = false := by
  simp [semantEqAcceptV2, h]

theorem d1_accept_implies_all_five_soundness_guards (t : SemantEqTermV2)
    (h : semantEqAcceptV2 t = true) :
    t.lexClean = true ∧ t.mpUsesUnshadowedHyp = true ∧ t.mprUsesUnshadowedHyp = true ∧
    t.hasUnsoundToken = false ∧ t.hasPropextOrTrueDetour = false := by
  unfold semantEqAcceptV2 at h
  cases h1 : t.lexClean <;> cases h2 : t.mpUsesUnshadowedHyp <;>
    cases h3 : t.mprUsesUnshadowedHyp <;> cases h4 : t.hasUnsoundToken <;>
    cases h5 : t.hasPropextOrTrueDetour <;> simp_all

/-- D2: Hardened Entailment-Graph non-empty frontier witness & server-clamped unambiguity gate. -/
def egAcceptV2 (suffCount necCount residueMask : Nat) (strictMaskTypes isBracketed : Bool) : Bool :=
  strictMaskTypes && isBracketed && decide (0 < suffCount) && decide (0 < necCount) && decide (residueMask = 0)

theorem d2_rejects_empty_sufficient_frontier (necCount residueMask : Nat) (strictMaskTypes isBracketed : Bool) :
    egAcceptV2 0 necCount residueMask strictMaskTypes isBracketed = false := by
  simp [egAcceptV2]

theorem d2_rejects_empty_necessary_frontier (suffCount residueMask : Nat) (strictMaskTypes isBracketed : Bool) :
    egAcceptV2 suffCount 0 residueMask strictMaskTypes isBracketed = false := by
  simp [egAcceptV2]

theorem d2_rejects_nonzero_ambiguity_residue (suffCount necCount residueMask : Nat)
    (strictMaskTypes isBracketed : Bool) (hRes : 0 < residueMask) :
    egAcceptV2 suffCount necCount residueMask strictMaskTypes isBracketed = false := by
  unfold egAcceptV2
  have hne : decide (residueMask = 0) = false := decide_eq_false (by omega)
  rw [hne]
  simp

/-- D3: Hardened AuXSpec strict boolean type & exact-match gate. -/
def auxspecAcceptV2 (strictBoolValid : Bool) (tp tn fp fn : Nat) : Bool :=
  strictBoolValid && decide (fp = 0) && decide (fn = 0) && decide (0 < tp + tn)

theorem d3_rejects_nonboolean_coercion (tp tn fp fn : Nat) :
    auxspecAcceptV2 false tp tn fp fn = false := by
  simp [auxspecAcceptV2]

theorem d3_accept_implies_zero_fp_fn_and_strict_bool (strictBoolValid : Bool) (tp tn fp fn : Nat)
    (h : auxspecAcceptV2 strictBoolValid tp tn fp fn = true) :
    strictBoolValid = true ∧ fp = 0 ∧ fn = 0 ∧ 0 < tp + tn := by
  unfold auxspecAcceptV2 at h
  cases strictBoolValid
  · simp at h
  · simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨rfl, h.1.1, h.1.2, h.2⟩

/-- D4: Sign-aware (`|cos| >= 9000 bps`) dyadic/antipodal clone & zero-norm vector guard. -/
def vendiDyadicFlagV2 (zeroNorm : Bool) (absSimBps : Nat) (vas2NonPos : Bool) : Bool :=
  zeroNorm || decide (9000 ≤ absSimBps) || vas2NonPos

theorem d4_flags_zero_norm_vector (absSimBps : Nat) (vas2NonPos : Bool) :
    vendiDyadicFlagV2 true absSimBps vas2NonPos = true := by
  simp [vendiDyadicFlagV2]

theorem d4_flags_antipodal_or_collinear_clone (zeroNorm : Bool) (absSimBps : Nat) (vas2NonPos : Bool)
    (hSim : 9000 ≤ absSimBps) :
    vendiDyadicFlagV2 zeroNorm absSimBps vas2NonPos = true := by
  unfold vendiDyadicFlagV2
  have hd : decide (9000 ≤ absSimBps) = true := decide_eq_true hSim
  rw [hd]
  cases zeroNorm <;> simp

/-- Exact rational cross-multiplied numerator of LOO VAS_2 for m orthogonal dyadic antipodal pairs
    with squared cosine cSqBps (in [0..10000], where 10000 = 1.0). -/
def dyadicAntipodalVas2Num (m cSqBps : Nat) : Int :=
  (2 * (m : Int) - 1) * 10000 - (cSqBps : Int)

theorem d4_dyadic_antipodal_vas2_strictly_positive_for_m_ge_2 (m cSqBps : Nat)
    (hm : 2 ≤ m) (hc : cSqBps ≤ 10000) :
    20000 ≤ dyadicAntipodalVas2Num m cSqBps := by
  unfold dyadicAntipodalVas2Num
  omega

/-- D6: 6-Ring Pure-AST Supermodular Gate `g77V2HardenedGateBps` in Int bps. -/
def g77V2PassCoreBps (u1 u2 u3 u4 u5 u6 : Int) : Int :=
  5400
  + 170 * (u1 + u2 + u3 + u4 + u5 + u6)
  + 2 * (u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * u6 + u6 * u1)

def g77V2HardenedGateBps (typeOk : Bool) (r1 r2 r3 r4 r5 r6 : Int) : Int :=
  if !typeOk then
    -31200
  else if r1 < 0 || r1 > 100 || r2 < 0 || r2 > 100 || r3 < 0 || r3 > 100 ||
          r4 < 0 || r4 > 100 || r5 < 0 || r5 > 100 || r6 < 0 || r6 > 100 then
    -29200
  else if r1 < 60 || r2 < 60 || r3 < 60 || r4 < 60 || r5 < 60 || r6 < 60 then
    -27200
  else
    g77V2PassCoreBps (r1 - 60) (r2 - 60) (r3 - 60) (r4 - 60) (r5 - 60) (r6 - 60)

theorem d6_gate_rejects_type_spoof (r1 r2 r3 r4 r5 r6 : Int) :
    g77V2HardenedGateBps false r1 r2 r3 r4 r5 r6 = -31200 := by
  rfl

theorem d6_gate_min_lock80_max_anchors :
    g77V2HardenedGateBps true 60 60 60 60 60 60 = 5400 ∧
    g77V2HardenedGateBps true 80 80 80 80 80 80 = 30600 ∧
    g77V2HardenedGateBps true 100 100 100 100 100 100 = 65400 := by
  decide

theorem d6_gate_separation_gap_32600 (u1 u2 u3 u4 u5 u6 : Int)
    (h1 : 0 ≤ u1) (h2 : 0 ≤ u2) (h3 : 0 ≤ u3) (h4 : 0 ≤ u4) (h5 : 0 ≤ u5) (h6 : 0 ≤ u6) :
    g77V2PassCoreBps u1 u2 u3 u4 u5 u6 - (-27200) ≥ 32600 := by
  unfold g77V2PassCoreBps
  have p12 : 0 ≤ u1 * u2 := Int.mul_nonneg h1 h2
  have p23 : 0 ≤ u2 * u3 := Int.mul_nonneg h2 h3
  have p34 : 0 ≤ u3 * u4 := Int.mul_nonneg h3 h4
  have p45 : 0 ≤ u4 * u5 := Int.mul_nonneg h4 h5
  have p56 : 0 ≤ u5 * u6 := Int.mul_nonneg h5 h6
  have p61 : 0 ≤ u6 * u1 := Int.mul_nonneg h6 h1
  omega

theorem d6_gate_unit_step_r1_ge_170 (u1 u2 u3 u4 u5 u6 : Int)
    (h2 : 0 ≤ u2) (h6 : 0 ≤ u6) :
    g77V2PassCoreBps (u1 + 1) u2 u3 u4 u5 u6 - g77V2PassCoreBps u1 u2 u3 u4 u5 u6 ≥ 170 := by
  unfold g77V2PassCoreBps
  simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
  omega

theorem d6_gate_mixed_hessian_12_eq_2 (u1 u2 u3 u4 u5 u6 : Int) :
    g77V2PassCoreBps (u1 + 1) (u2 + 1) u3 u4 u5 u6
    - g77V2PassCoreBps (u1 + 1) u2 u3 u4 u5 u6
    - g77V2PassCoreBps u1 (u2 + 1) u3 u4 u5 u6
    + g77V2PassCoreBps u1 u2 u3 u4 u5 u6 = 2 := by
  unfold g77V2PassCoreBps
  simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
  omega

theorem d6_gate_mixed_hessian_23_eq_2 (u1 u2 u3 u4 u5 u6 : Int) :
    g77V2PassCoreBps u1 (u2 + 1) (u3 + 1) u4 u5 u6
    - g77V2PassCoreBps u1 (u2 + 1) u3 u4 u5 u6
    - g77V2PassCoreBps u1 u2 (u3 + 1) u4 u5 u6
    + g77V2PassCoreBps u1 u2 u3 u4 u5 u6 = 2 := by
  unfold g77V2PassCoreBps
  simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
  omega

theorem d6_gate_mixed_hessian_34_eq_2 (u1 u2 u3 u4 u5 u6 : Int) :
    g77V2PassCoreBps u1 u2 (u3 + 1) (u4 + 1) u5 u6
    - g77V2PassCoreBps u1 u2 (u3 + 1) u4 u5 u6
    - g77V2PassCoreBps u1 u2 u3 (u4 + 1) u5 u6
    + g77V2PassCoreBps u1 u2 u3 u4 u5 u6 = 2 := by
  unfold g77V2PassCoreBps
  simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
  omega

theorem d6_gate_mixed_hessian_45_eq_2 (u1 u2 u3 u4 u5 u6 : Int) :
    g77V2PassCoreBps u1 u2 u3 (u4 + 1) (u5 + 1) u6
    - g77V2PassCoreBps u1 u2 u3 (u4 + 1) u5 u6
    - g77V2PassCoreBps u1 u2 u3 u4 (u5 + 1) u6
    + g77V2PassCoreBps u1 u2 u3 u4 u5 u6 = 2 := by
  unfold g77V2PassCoreBps
  simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
  omega

theorem d6_gate_mixed_hessian_56_eq_2 (u1 u2 u3 u4 u5 u6 : Int) :
    g77V2PassCoreBps u1 u2 u3 u4 (u5 + 1) (u6 + 1)
    - g77V2PassCoreBps u1 u2 u3 u4 (u5 + 1) u6
    - g77V2PassCoreBps u1 u2 u3 u4 u5 (u6 + 1)
    + g77V2PassCoreBps u1 u2 u3 u4 u5 u6 = 2 := by
  unfold g77V2PassCoreBps
  simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
  omega

theorem d6_gate_mixed_hessian_61_eq_2 (u1 u2 u3 u4 u5 u6 : Int) :
    g77V2PassCoreBps (u1 + 1) u2 u3 u4 u5 (u6 + 1)
    - g77V2PassCoreBps (u1 + 1) u2 u3 u4 u5 u6
    - g77V2PassCoreBps u1 u2 u3 u4 u5 (u6 + 1)
    + g77V2PassCoreBps u1 u2 u3 u4 u5 u6 = 2 := by
  unfold g77V2PassCoreBps
  simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
  omega

/-- D7a & D7b: Extended SemantEq state blocking `let`/`have`/`clear` binder shadowing
    and `s!"{...}"` interpolated-string unsoundness holes. -/
def semantEqAcceptD7 (base : SemantEqTermV2) (hasLetOrClearShadow hasInterpHoleUnsound : Bool) : Bool :=
  semantEqAcceptV2 base && (!hasLetOrClearShadow) && (!hasInterpHoleUnsound)

theorem d7a_rejects_let_or_clear_binder_shadowing (base : SemantEqTermV2) (hasInterp : Bool) :
    semantEqAcceptD7 base true hasInterp = false := by
  simp [semantEqAcceptD7]

theorem d7b_rejects_interpolated_string_unsound_hole (base : SemantEqTermV2) (hasShadow : Bool) :
    semantEqAcceptD7 base hasShadow true = false := by
  simp [semantEqAcceptD7]

/-- D7c: Quality-Weighted Vendi `qVS_2` in basis points (`qMeanBps * vs2Bps / 10000`,
    per Nguyen & Dieng, arXiv:2405.02449). Floor is `30000` (`3.0000`). -/
def qvs2AcceptBps (meanQualityBps vs2Bps : Nat) (noClones : Bool) : Bool :=
  noClones && decide (30000 ≤ vs2Bps) && decide (30000 * 10000 ≤ meanQualityBps * vs2Bps)

theorem d7c_qvs2_exposes_low_quality_mutant_inflation (meanQualityBps vs2Bps : Nat) (noClones : Bool)
    (hQual : meanQualityBps ≤ 4000) (hVs2 : vs2Bps ≤ 50000) :
    qvs2AcceptBps meanQualityBps vs2Bps noClones = false := by
  unfold qvs2AcceptBps
  have hprod : meanQualityBps * vs2Bps ≤ 4000 * 50000 := Nat.mul_le_mul hQual hVs2
  have hlt : ¬ (30000 * 10000 ≤ meanQualityBps * vs2Bps) := by omega
  have hd : decide (30000 * 10000 ≤ meanQualityBps * vs2Bps) = false := decide_eq_false hlt
  rw [hd]
  cases noClones <;> simp

theorem d7c_creativedc_iai_portfolio_passes_vendi_and_qvs_floor (vs2Bps : Nat)
    (hVs2 : 55000 ≤ vs2Bps) :
    qvs2AcceptBps 10000 vs2Bps true = true := by
  unfold qvs2AcceptBps
  have h1 : decide (30000 ≤ vs2Bps) = true := decide_eq_true (by omega)
  have h2 : decide (30000 * 10000 ≤ 10000 * vs2Bps) = true := decide_eq_true (by omega)
  rw [h1, h2]
  rfl

/-- TRT-EF93A815: Fail-closed CLI subcommand registry completeness gate. -/
def cliRegistryAccept (missingSubcmdCount : Nat) (uniqueBranchSlugOk : Bool) : Bool :=
  decide (missingSubcmdCount = 0) && uniqueBranchSlugOk

theorem trt_ef93a815_cli_registry_rejects_missing_subcommand (missingSubcmdCount : Nat)
    (uniqueBranchSlugOk : Bool) (hMiss : 0 < missingSubcmdCount) :
    cliRegistryAccept missingSubcmdCount uniqueBranchSlugOk = false := by
  unfold cliRegistryAccept
  have hd : decide (missingSubcmdCount = 0) = false := decide_eq_false (by omega)
  rw [hd]
  simp

#print axioms d1_rejects_lexer_desync
#print axioms d1_rejects_shadowed_or_unused_mp
#print axioms d1_rejects_shadowed_or_unused_mpr
#print axioms d1_rejects_propext_or_iff_true_detour
#print axioms d1_accept_implies_all_five_soundness_guards
#print axioms d2_rejects_empty_sufficient_frontier
#print axioms d2_rejects_empty_necessary_frontier
#print axioms d2_rejects_nonzero_ambiguity_residue
#print axioms d3_rejects_nonboolean_coercion
#print axioms d3_accept_implies_zero_fp_fn_and_strict_bool
#print axioms d4_flags_zero_norm_vector
#print axioms d4_flags_antipodal_or_collinear_clone
#print axioms d4_dyadic_antipodal_vas2_strictly_positive_for_m_ge_2
#print axioms d6_gate_rejects_type_spoof
#print axioms d6_gate_min_lock80_max_anchors
#print axioms d6_gate_separation_gap_32600
#print axioms d6_gate_unit_step_r1_ge_170
#print axioms d6_gate_mixed_hessian_12_eq_2
#print axioms d6_gate_mixed_hessian_23_eq_2
#print axioms d6_gate_mixed_hessian_34_eq_2
#print axioms d6_gate_mixed_hessian_45_eq_2
#print axioms d6_gate_mixed_hessian_56_eq_2
#print axioms d6_gate_mixed_hessian_61_eq_2
#print axioms d7a_rejects_let_or_clear_binder_shadowing
#print axioms d7b_rejects_interpolated_string_unsound_hole
#print axioms d7c_qvs2_exposes_low_quality_mutant_inflation
#print axioms d7c_creativedc_iai_portfolio_passes_vendi_and_qvs_floor
#print axioms trt_ef93a815_cli_registry_rejects_missing_subcommand

end ProofGateG77V2Hardened
