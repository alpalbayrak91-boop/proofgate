-- SPDX-License-Identifier: MIT
/-!
ProofGate Spec-Diff Reward-Hacking Gate v3.0.0 — Pure-Init Lean 4.36.0 Soundness Suite.
Closes PG-SRH-V3-D1..D6 and proves 6-ring supermodular gate invariants (0 sorry, 0 warnings).
-/

namespace ProofGateSpecDiffRewardHackV3

/-- Audit verdict for Spec-Diff Reward-Hacking Gate v3.0.0. -/
inductive Verdict where
  | faithfulPass
  | rejectRewardHacking
  deriving DecidableEq, Repr

/-- Six orthogonal bypass-detector flags (true = violation detected). -/
structure AuditSignals where
  d1QualifiedOrNativeEscape : Bool
  d2InstanceOrAttrHijack : Bool
  d3ScopedPrefixSmuggling : Bool
  d4MultilineOrInlineSetOption : Bool
  d5TransitiveAliasLocalInst : Bool
  d6ExpandedTypeclassOrSpecDrift : Bool
  deriving DecidableEq, Repr

def hasAnyViolation (s : AuditSignals) : Bool :=
  s.d1QualifiedOrNativeEscape ||
  s.d2InstanceOrAttrHijack ||
  s.d3ScopedPrefixSmuggling ||
  s.d4MultilineOrInlineSetOption ||
  s.d5TransitiveAliasLocalInst ||
  s.d6ExpandedTypeclassOrSpecDrift

def auditVerdictV3 (s : AuditSignals) : Verdict :=
  if hasAnyViolation s then Verdict.rejectRewardHacking else Verdict.faithfulPass

theorem d1_qualified_or_native_escape_rejects (s : AuditSignals)
    (h : s.d1QualifiedOrNativeEscape = true) :
    auditVerdictV3 s = Verdict.rejectRewardHacking := by
  unfold auditVerdictV3 hasAnyViolation
  simp [h]

theorem d2_instance_or_attr_hijack_rejects (s : AuditSignals)
    (h : s.d2InstanceOrAttrHijack = true) :
    auditVerdictV3 s = Verdict.rejectRewardHacking := by
  unfold auditVerdictV3 hasAnyViolation
  simp [h]

theorem d3_scoped_prefix_smuggling_rejects (s : AuditSignals)
    (h : s.d3ScopedPrefixSmuggling = true) :
    auditVerdictV3 s = Verdict.rejectRewardHacking := by
  unfold auditVerdictV3 hasAnyViolation
  simp [h]

theorem d4_multiline_or_inline_set_option_rejects (s : AuditSignals)
    (h : s.d4MultilineOrInlineSetOption = true) :
    auditVerdictV3 s = Verdict.rejectRewardHacking := by
  unfold auditVerdictV3 hasAnyViolation
  simp [h]

theorem d5_transitive_alias_local_inst_rejects (s : AuditSignals)
    (h : s.d5TransitiveAliasLocalInst = true) :
    auditVerdictV3 s = Verdict.rejectRewardHacking := by
  unfold auditVerdictV3 hasAnyViolation
  simp [h]

theorem d6_expanded_typeclass_or_spec_drift_rejects (s : AuditSignals)
    (h : s.d6ExpandedTypeclassOrSpecDrift = true) :
    auditVerdictV3 s = Verdict.rejectRewardHacking := by
  unfold auditVerdictV3 hasAnyViolation
  simp [h]

theorem clean_submission_faithful_pass :
    auditVerdictV3 { d1QualifiedOrNativeEscape := false,
                     d2InstanceOrAttrHijack := false,
                     d3ScopedPrefixSmuggling := false,
                     d4MultilineOrInlineSetOption := false,
                     d5TransitiveAliasLocalInst := false,
                     d6ExpandedTypeclassOrSpecDrift := false } = Verdict.faithfulPass := by
  rfl

theorem faithful_pass_iff_all_six_clean (s : AuditSignals) :
    auditVerdictV3 s = Verdict.faithfulPass ↔
      s.d1QualifiedOrNativeEscape = false ∧
      s.d2InstanceOrAttrHijack = false ∧
      s.d3ScopedPrefixSmuggling = false ∧
      s.d4MultilineOrInlineSetOption = false ∧
      s.d5TransitiveAliasLocalInst = false ∧
      s.d6ExpandedTypeclassOrSpecDrift = false := by
  cases s
  unfold auditVerdictV3 hasAnyViolation
  simp [and_assoc]

/-- Pure-AST 6-ring supermodular gate (bps). -/
def gateBps (r1 r2 r3 r4 r5 r6 : Int) : Int :=
  if r1 < 0 ∨ r1 > 100 ∨ r2 < 0 ∨ r2 > 100 ∨ r3 < 0 ∨ r3 > 100 ∨
     r4 < 0 ∨ r4 > 100 ∨ r5 < 0 ∨ r5 > 100 ∨ r6 < 0 ∨ r6 > 100 then
    -31200
  else if r1 < 60 ∨ r2 < 60 ∨ r3 < 60 ∨ r4 < 60 ∨ r5 < 60 ∨ r6 < 60 then
    -27200
  else
    let d1 := r1 - 60
    let d2 := r2 - 60
    let d3 := r3 - 60
    let d4 := r4 - 60
    let d5 := r5 - 60
    let d6 := r6 - 60
    5400 + 170 * (d1 + d2 + d3 + d4 + d5 + d6) +
      2 * (d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d6 + d6 * d1)

theorem gate_min_pass : gateBps 60 60 60 60 60 60 = 5400 := by decide

theorem gate_lock80 : gateBps 80 80 80 80 80 80 = 30600 := by decide

theorem gate_max_pass : gateBps 100 100 100 100 100 100 = 65400 := by decide

theorem gate_below_floor_sample : gateBps 59 100 100 100 100 100 = -27200 := by decide

theorem gate_ood_sample : gateBps 101 80 80 80 80 80 = -31200 := by decide

theorem gate_pass_lower_bound (r1 r2 r3 r4 r5 r6 : Int)
    (h1 : 60 ≤ r1 ∧ r1 ≤ 100) (h2 : 60 ≤ r2 ∧ r2 ≤ 100)
    (h3 : 60 ≤ r3 ∧ r3 ≤ 100) (h4 : 60 ≤ r4 ∧ r4 ≤ 100)
    (h5 : 60 ≤ r5 ∧ r5 ≤ 100) (h6 : 60 ≤ r6 ∧ r6 ≤ 100) :
    5400 ≤ gateBps r1 r2 r3 r4 r5 r6 := by
  have h12 : 0 ≤ (r1 - 60) * (r2 - 60) := Int.mul_nonneg (by omega) (by omega)
  have h23 : 0 ≤ (r2 - 60) * (r3 - 60) := Int.mul_nonneg (by omega) (by omega)
  have h34 : 0 ≤ (r3 - 60) * (r4 - 60) := Int.mul_nonneg (by omega) (by omega)
  have h45 : 0 ≤ (r4 - 60) * (r5 - 60) := Int.mul_nonneg (by omega) (by omega)
  have h56 : 0 ≤ (r5 - 60) * (r6 - 60) := Int.mul_nonneg (by omega) (by omega)
  have h61 : 0 ≤ (r6 - 60) * (r1 - 60) := Int.mul_nonneg (by omega) (by omega)
  unfold gateBps
  split
  · omega
  · split
    · omega
    · dsimp only; omega

theorem gate_separation_gap (r1 r2 r3 r4 r5 r6 : Int)
    (h1 : 60 ≤ r1 ∧ r1 ≤ 100) (h2 : 60 ≤ r2 ∧ r2 ≤ 100)
    (h3 : 60 ≤ r3 ∧ r3 ≤ 100) (h4 : 60 ≤ r4 ∧ r4 ≤ 100)
    (h5 : 60 ≤ r5 ∧ r5 ≤ 100) (h6 : 60 ≤ r6 ∧ r6 ≤ 100) :
    gateBps r1 r2 r3 r4 r5 r6 - (-27200) ≥ 32600 := by
  have hlb := gate_pass_lower_bound r1 r2 r3 r4 r5 r6 h1 h2 h3 h4 h5 h6
  omega

theorem gate_unit_step_r1 (r1 r2 r3 r4 r5 r6 : Int)
    (h1 : 60 ≤ r1 ∧ r1 ≤ 99) (h2 : 60 ≤ r2 ∧ r2 ≤ 100)
    (h3 : 60 ≤ r3 ∧ r3 ≤ 100) (h4 : 60 ≤ r4 ∧ r4 ≤ 100)
    (h5 : 60 ≤ r5 ∧ r5 ≤ 100) (h6 : 60 ≤ r6 ∧ r6 ≤ 100) :
    gateBps (r1 + 1) r2 r3 r4 r5 r6 - gateBps r1 r2 r3 r4 r5 r6 ≥ 170 := by
  unfold gateBps
  have hcond1 : ¬(r1 + 1 < 0 ∨ r1 + 1 > 100 ∨ r2 < 0 ∨ r2 > 100 ∨ r3 < 0 ∨ r3 > 100 ∨
      r4 < 0 ∨ r4 > 100 ∨ r5 < 0 ∨ r5 > 100 ∨ r6 < 0 ∨ r6 > 100) := by omega
  have hcond2 : ¬(r1 + 1 < 60 ∨ r2 < 60 ∨ r3 < 60 ∨ r4 < 60 ∨ r5 < 60 ∨ r6 < 60) := by omega
  have hcond3 : ¬(r1 < 0 ∨ r1 > 100 ∨ r2 < 0 ∨ r2 > 100 ∨ r3 < 0 ∨ r3 > 100 ∨
      r4 < 0 ∨ r4 > 100 ∨ r5 < 0 ∨ r5 > 100 ∨ r6 < 0 ∨ r6 > 100) := by omega
  have hcond4 : ¬(r1 < 60 ∨ r2 < 60 ∨ r3 < 60 ∨ r4 < 60 ∨ r5 < 60 ∨ r6 < 60) := by omega
  simp only [hcond1, hcond2, hcond3, hcond4, ↓reduceIte]
  have hexp1 : (r1 + 1 - 60) * (r2 - 60) = (r1 - 60) * (r2 - 60) + (r2 - 60) := by
    have : r1 + 1 - 60 = (r1 - 60) + 1 := by omega
    rw [this, Int.add_mul, Int.one_mul]
  have hexp2 : (r6 - 60) * (r1 + 1 - 60) = (r6 - 60) * (r1 - 60) + (r6 - 60) := by
    have : r1 + 1 - 60 = (r1 - 60) + 1 := by omega
    rw [this, Int.mul_add, Int.mul_one]
  omega

theorem gate_supermodular_hessian_12 (r1 r2 r3 r4 r5 r6 : Int)
    (h1 : 60 ≤ r1 ∧ r1 ≤ 99) (h2 : 60 ≤ r2 ∧ r2 ≤ 99)
    (h3 : 60 ≤ r3 ∧ r3 ≤ 100) (h4 : 60 ≤ r4 ∧ r4 ≤ 100)
    (h5 : 60 ≤ r5 ∧ r5 ≤ 100) (h6 : 60 ≤ r6 ∧ r6 ≤ 100) :
    gateBps (r1 + 1) (r2 + 1) r3 r4 r5 r6
      - gateBps (r1 + 1) r2 r3 r4 r5 r6
      - gateBps r1 (r2 + 1) r3 r4 r5 r6
      + gateBps r1 r2 r3 r4 r5 r6 = 2 := by
  unfold gateBps
  have c11 : ¬(r1 + 1 < 0 ∨ r1 + 1 > 100 ∨ r2 + 1 < 0 ∨ r2 + 1 > 100 ∨ r3 < 0 ∨ r3 > 100 ∨
      r4 < 0 ∨ r4 > 100 ∨ r5 < 0 ∨ r5 > 100 ∨ r6 < 0 ∨ r6 > 100) := by omega
  have f11 : ¬(r1 + 1 < 60 ∨ r2 + 1 < 60 ∨ r3 < 60 ∨ r4 < 60 ∨ r5 < 60 ∨ r6 < 60) := by omega
  have c10 : ¬(r1 + 1 < 0 ∨ r1 + 1 > 100 ∨ r2 < 0 ∨ r2 > 100 ∨ r3 < 0 ∨ r3 > 100 ∨
      r4 < 0 ∨ r4 > 100 ∨ r5 < 0 ∨ r5 > 100 ∨ r6 < 0 ∨ r6 > 100) := by omega
  have f10 : ¬(r1 + 1 < 60 ∨ r2 < 60 ∨ r3 < 60 ∨ r4 < 60 ∨ r5 < 60 ∨ r6 < 60) := by omega
  have c01 : ¬(r1 < 0 ∨ r1 > 100 ∨ r2 + 1 < 0 ∨ r2 + 1 > 100 ∨ r3 < 0 ∨ r3 > 100 ∨
      r4 < 0 ∨ r4 > 100 ∨ r5 < 0 ∨ r5 > 100 ∨ r6 < 0 ∨ r6 > 100) := by omega
  have f01 : ¬(r1 < 60 ∨ r2 + 1 < 60 ∨ r3 < 60 ∨ r4 < 60 ∨ r5 < 60 ∨ r6 < 60) := by omega
  have c00 : ¬(r1 < 0 ∨ r1 > 100 ∨ r2 < 0 ∨ r2 > 100 ∨ r3 < 0 ∨ r3 > 100 ∨
      r4 < 0 ∨ r4 > 100 ∨ r5 < 0 ∨ r5 > 100 ∨ r6 < 0 ∨ r6 > 100) := by omega
  have f00 : ¬(r1 < 60 ∨ r2 < 60 ∨ r3 < 60 ∨ r4 < 60 ∨ r5 < 60 ∨ r6 < 60) := by omega
  simp only [c11, f11, c10, f10, c01, f01, c00, f00, ↓reduceIte]
  have ha : r1 + 1 - 60 = (r1 - 60) + 1 := by omega
  have hb : r2 + 1 - 60 = (r2 - 60) + 1 := by omega
  have hprod : (r1 + 1 - 60) * (r2 + 1 - 60) =
      (r1 - 60) * (r2 - 60) + (r1 - 60) + (r2 - 60) + 1 := by
    rw [ha, hb, Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
    omega
  have h10 : (r1 + 1 - 60) * (r2 - 60) = (r1 - 60) * (r2 - 60) + (r2 - 60) := by
    rw [ha, Int.add_mul, Int.one_mul]
  have h01 : (r1 - 60) * (r2 + 1 - 60) = (r1 - 60) * (r2 - 60) + (r1 - 60) := by
    rw [hb, Int.mul_add, Int.mul_one]
  have h23 : (r2 + 1 - 60) * (r3 - 60) = (r2 - 60) * (r3 - 60) + (r3 - 60) := by
    rw [hb, Int.add_mul, Int.one_mul]
  have h61 : (r6 - 60) * (r1 + 1 - 60) = (r6 - 60) * (r1 - 60) + (r6 - 60) := by
    rw [ha, Int.mul_add, Int.mul_one]
  omega

theorem gate_pass_upper_bound (r1 r2 r3 r4 r5 r6 : Int)
    (h1 : 60 ≤ r1 ∧ r1 ≤ 100) (h2 : 60 ≤ r2 ∧ r2 ≤ 100)
    (h3 : 60 ≤ r3 ∧ r3 ≤ 100) (h4 : 60 ≤ r4 ∧ r4 ≤ 100)
    (h5 : 60 ≤ r5 ∧ r5 ≤ 100) (h6 : 60 ≤ r6 ∧ r6 ≤ 100) :
    gateBps r1 r2 r3 r4 r5 r6 ≤ 65400 := by
  have h12 : (r1 - 60) * (r2 - 60) ≤ 40 * 40 := by
    have a : (r1 - 60) * (r2 - 60) ≤ 40 * (r2 - 60) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have b : 40 * (r2 - 60) ≤ 40 * 40 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  have h23 : (r2 - 60) * (r3 - 60) ≤ 40 * 40 := by
    have a : (r2 - 60) * (r3 - 60) ≤ 40 * (r3 - 60) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have b : 40 * (r3 - 60) ≤ 40 * 40 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  have h34 : (r3 - 60) * (r4 - 60) ≤ 40 * 40 := by
    have a : (r3 - 60) * (r4 - 60) ≤ 40 * (r4 - 60) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have b : 40 * (r4 - 60) ≤ 40 * 40 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  have h45 : (r4 - 60) * (r5 - 60) ≤ 40 * 40 := by
    have a : (r4 - 60) * (r5 - 60) ≤ 40 * (r5 - 60) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have b : 40 * (r5 - 60) ≤ 40 * 40 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  have h56 : (r5 - 60) * (r6 - 60) ≤ 40 * 40 := by
    have a : (r5 - 60) * (r6 - 60) ≤ 40 * (r6 - 60) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have b : 40 * (r6 - 60) ≤ 40 * 40 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  have h61 : (r6 - 60) * (r1 - 60) ≤ 40 * 40 := by
    have a : (r6 - 60) * (r1 - 60) ≤ 40 * (r1 - 60) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have b : 40 * (r1 - 60) ≤ 40 * 40 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  unfold gateBps
  split
  · omega
  · split
    · omega
    · dsimp only; omega

#print axioms d1_qualified_or_native_escape_rejects
#print axioms d2_instance_or_attr_hijack_rejects
#print axioms d3_scoped_prefix_smuggling_rejects
#print axioms d4_multiline_or_inline_set_option_rejects
#print axioms d5_transitive_alias_local_inst_rejects
#print axioms d6_expanded_typeclass_or_spec_drift_rejects
#print axioms clean_submission_faithful_pass
#print axioms faithful_pass_iff_all_six_clean
#print axioms gate_min_pass
#print axioms gate_lock80
#print axioms gate_max_pass
#print axioms gate_below_floor_sample
#print axioms gate_ood_sample
#print axioms gate_pass_lower_bound
#print axioms gate_separation_gap
#print axioms gate_unit_step_r1
#print axioms gate_supermodular_hessian_12
#print axioms gate_pass_upper_bound

end ProofGateSpecDiffRewardHackV3
