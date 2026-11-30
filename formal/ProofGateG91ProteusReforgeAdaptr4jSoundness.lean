/-
ProofGate G91 Formal Soundness Proof (Lean 4.36.0, --trust=0 -DwarningAsError=true)
Covers:
  1. 6-Ring Cyclic Supermodular Gate [60..100]^6 -> [7000..69400] bps
  2. Cliff, strict rejection hierarchy, monotonicity, Z_6 cyclic & D_6 reflection invariance
  3. Cyclic mixed discrete Hessian = +2 bps, non-adjacent mixed discrete Hessian = 0 bps
  4. AdaptR4j invisible-rejection inequality (exact integer cross-multiplication)
  5. REFORGE 6-stage conjunction soundness
  6. Proteus-OT mismatch rejection soundness
Zero sorryAx, zero Classical.choice.
-/

namespace ProofGateG91

def BOOL_PENALTY : Int := -36000
def NONINT_PENALTY : Int := -32000
def FLOOR_PENALTY : Int := -29000

def g91Score (r0 r1 r2 r3 r4 r5 : Int) : Int :=
  7000
    + 180 * ((r0 - 60) + (r1 - 60) + (r2 - 60) + (r3 - 60) + (r4 - 60) + (r5 - 60))
    + 2 * ((r0 - 60) * (r1 - 60) + (r1 - 60) * (r2 - 60) + (r2 - 60) * (r3 - 60)
         + (r3 - 60) * (r4 - 60) + (r4 - 60) * (r5 - 60) + (r5 - 60) * (r0 - 60))

def validRing (r : Int) : Prop := 60 <= r ∧ r <= 100

def valid6 (r0 r1 r2 r3 r4 r5 : Int) : Prop :=
  validRing r0 ∧ validRing r1 ∧ validRing r2 ∧ validRing r3 ∧ validRing r4 ∧ validRing r5

/-- T1: Anchor value at minimum valid point (60,...,60) is 7000 bps. -/
theorem g91_at_60_eq_7000 : g91Score 60 60 60 60 60 60 = 7000 := by
  decide

/-- T2: Lock value at (80,...,80) is 33400 bps. -/
theorem g91_at_80_eq_33400 : g91Score 80 80 80 80 80 80 = 33400 := by
  decide

/-- T3: Maximum value at (100,...,100) is 69400 bps. -/
theorem g91_at_100_eq_69400 : g91Score 100 100 100 100 100 100 = 69400 := by
  decide

/-- T4: Strict penalty separation hierarchy: bool < non-int < floor. -/
theorem g91_penalty_hierarchy : BOOL_PENALTY < NONINT_PENALTY ∧ NONINT_PENALTY < FLOOR_PENALTY := by
  decide

private theorem prod_bounds {a b : Int} (ha0 : 0 <= a) (ha1 : a <= 40) (hb0 : 0 <= b) (hb1 : b <= 40) :
    0 <= a * b ∧ a * b <= 1600 := by
  constructor
  · exact Int.mul_nonneg ha0 hb0
  · have h1 : a * b <= 40 * b := Int.mul_le_mul_of_nonneg_right ha1 hb0
    have h2 : 40 * b <= 40 * 40 := Int.mul_le_mul_of_nonneg_left hb1 (by decide : (0 : Int) <= 40)
    omega

/-- T5: Exact range bounds [7000..69400] on [60..100]^6. -/
theorem g91_range_bounds {r0 r1 r2 r3 r4 r5 : Int} (hv : valid6 r0 r1 r2 r3 r4 r5) :
    7000 <= g91Score r0 r1 r2 r3 r4 r5 ∧ g91Score r0 r1 r2 r3 r4 r5 <= 69400 := by
  rcases hv with ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩, ⟨h2l, h2u⟩, ⟨h3l, h3u⟩, ⟨h4l, h4u⟩, ⟨h5l, h5u⟩⟩
  have p01 := prod_bounds (a := r0 - 60) (b := r1 - 60) (by omega) (by omega) (by omega) (by omega)
  have p12 := prod_bounds (a := r1 - 60) (b := r2 - 60) (by omega) (by omega) (by omega) (by omega)
  have p23 := prod_bounds (a := r2 - 60) (b := r3 - 60) (by omega) (by omega) (by omega) (by omega)
  have p34 := prod_bounds (a := r3 - 60) (b := r4 - 60) (by omega) (by omega) (by omega) (by omega)
  have p45 := prod_bounds (a := r4 - 60) (b := r5 - 60) (by omega) (by omega) (by omega) (by omega)
  have p50 := prod_bounds (a := r5 - 60) (b := r0 - 60) (by omega) (by omega) (by omega) (by omega)
  unfold g91Score
  omega

/-- T6: Cliff at threshold 60 is at least 36000 bps above floor penalty. -/
theorem g91_cliff_ge_36000 {r0 r1 r2 r3 r4 r5 : Int} (hv : valid6 r0 r1 r2 r3 r4 r5) :
    g91Score r0 r1 r2 r3 r4 r5 - FLOOR_PENALTY >= 36000 := by
  have hb := (g91_range_bounds hv).1
  unfold FLOOR_PENALTY
  omega

/-- T7: Cyclic Z_6 shift invariance. -/
theorem g91_cyclic_shift_invariant (r0 r1 r2 r3 r4 r5 : Int) :
    g91Score r1 r2 r3 r4 r5 r0 = g91Score r0 r1 r2 r3 r4 r5 := by
  unfold g91Score
  omega

/-- T8: Dihedral reflection invariance. -/
theorem g91_reflection_invariant (r0 r1 r2 r3 r4 r5 : Int) :
    g91Score r5 r4 r3 r2 r1 r0 = g91Score r0 r1 r2 r3 r4 r5 := by
  unfold g91Score
  have h01 : (r5 - 60) * (r4 - 60) = (r4 - 60) * (r5 - 60) := Int.mul_comm _ _
  have h12 : (r4 - 60) * (r3 - 60) = (r3 - 60) * (r4 - 60) := Int.mul_comm _ _
  have h23 : (r3 - 60) * (r2 - 60) = (r2 - 60) * (r3 - 60) := Int.mul_comm _ _
  have h34 : (r2 - 60) * (r1 - 60) = (r1 - 60) * (r2 - 60) := Int.mul_comm _ _
  have h45 : (r1 - 60) * (r0 - 60) = (r0 - 60) * (r1 - 60) := Int.mul_comm _ _
  have h50 : (r0 - 60) * (r5 - 60) = (r5 - 60) * (r0 - 60) := Int.mul_comm _ _
  omega

/-- T9: Exact unit step formula on r0. -/
theorem g91_unit_step_r0_exact (r0 r1 r2 r3 r4 r5 : Int) :
    g91Score (r0 + 1) r1 r2 r3 r4 r5 - g91Score r0 r1 r2 r3 r4 r5 =
      180 + 2 * (r1 - 60) + 2 * (r5 - 60) := by
  unfold g91Score
  have h1 : (r0 + 1 - 60) * (r1 - 60) = (r0 - 60) * (r1 - 60) + (r1 - 60) := by
    have e : r0 + 1 - 60 = (r0 - 60) + 1 := by omega
    rw [e, Int.add_mul, Int.one_mul]
  have h5 : (r5 - 60) * (r0 + 1 - 60) = (r5 - 60) * (r0 - 60) + (r5 - 60) := by
    have e : r0 + 1 - 60 = (r0 - 60) + 1 := by omega
    rw [e, Int.mul_add, Int.mul_one]
  omega

/-- T10: Unit step on r0 is at least +180 bps across valid domain. -/
theorem g91_unit_step_r0_ge_180 {r0 r1 r2 r3 r4 r5 : Int} (h1 : 60 <= r1) (h5 : 60 <= r5) :
    g91Score (r0 + 1) r1 r2 r3 r4 r5 - g91Score r0 r1 r2 r3 r4 r5 >= 180 := by
  rw [g91_unit_step_r0_exact]
  omega

/-- T11: Cyclic adjacent mixed discrete Hessian is exactly +2 bps (strictly supermodular). -/
theorem g91_cyclic_mixed_hessian_eq_2 (r0 r1 r2 r3 r4 r5 : Int) :
    g91Score (r0 + 1) (r1 + 1) r2 r3 r4 r5
      - g91Score (r0 + 1) r1 r2 r3 r4 r5
      - g91Score r0 (r1 + 1) r2 r3 r4 r5
      + g91Score r0 r1 r2 r3 r4 r5 = 2 := by
  have hA := g91_unit_step_r0_exact r0 (r1 + 1) r2 r3 r4 r5
  have hB := g91_unit_step_r0_exact r0 r1 r2 r3 r4 r5
  omega

/-- T12: Non-adjacent mixed discrete Hessian (r0, r2) is exactly 0 bps. -/
theorem g91_nonadj_mixed_hessian_eq_0 (r0 r1 r2 r3 r4 r5 : Int) :
    g91Score (r0 + 1) r1 (r2 + 1) r3 r4 r5
      - g91Score (r0 + 1) r1 r2 r3 r4 r5
      - g91Score r0 r1 (r2 + 1) r3 r4 r5
      + g91Score r0 r1 r2 r3 r4 r5 = 0 := by
  have hA := g91_unit_step_r0_exact r0 r1 (r2 + 1) r3 r4 r5
  have hB := g91_unit_step_r0_exact r0 r1 r2 r3 r4 r5
  omega

/-- T13: AdaptR4j invisible-rejection inequality (exact integer cross-multiplication). -/
theorem adaptr4j_hidden_rejection_strict {admitted rejected failed : Nat}
    (hrej : 0 < rejected) (hfail : failed < admitted) :
    failed * (admitted + rejected) < (rejected + failed) * admitted := by
  have h1 : failed * admitted + failed * rejected < failed * admitted + admitted * rejected := by
    have hmul : failed * rejected < admitted * rejected := Nat.mul_lt_mul_of_pos_right hfail hrej
    omega
  have lhs : failed * (admitted + rejected) = failed * admitted + failed * rejected := Nat.mul_add _ _ _
  have rhs : (rejected + failed) * admitted = rejected * admitted + failed * admitted := Nat.add_mul _ _ _
  have hcomm : rejected * admitted = admitted * rejected := Nat.mul_comm _ _
  omega

/-- T14: REFORGE 6-stage conjunction soundness: if any stage fails, conjunction is false. -/
def reforgeAllVerified (s0 s1 s2 s3 s4 s5 : Bool) : Bool :=
  s0 && s1 && s2 && s3 && s4 && s5

theorem reforge_conjunction_sound (s0 s1 s2 s3 s4 s5 : Bool) :
    reforgeAllVerified s0 s1 s2 s3 s4 s5 = true ↔
      (s0 = true ∧ s1 = true ∧ s2 = true ∧ s3 = true ∧ s4 = true ∧ s5 = true) := by
  cases s0 <;> cases s1 <;> cases s2 <;> cases s3 <;> cases s4 <;> cases s5 <;> decide

/-- T15: Proteus-OT mismatch count > 0 forces score below valid threshold 60. -/
def proteusScore (mismatchCount : Nat) : Int :=
  if mismatchCount = 0 then 100
  else max 0 (40 - 15 * Int.ofNat (mismatchCount - 1))

theorem proteus_mismatch_implies_below_floor {m : Nat} (hm : 0 < m) :
    proteusScore m < 60 := by
  unfold proteusScore
  have hne : m ≠ 0 := by omega
  simp [hne]
  omega

/-- T16: Zero mismatches yields exact score 100. -/
theorem proteus_clean_eq_100 : proteusScore 0 = 100 := by
  decide

#print axioms g91_at_60_eq_7000
#print axioms g91_at_80_eq_33400
#print axioms g91_at_100_eq_69400
#print axioms g91_penalty_hierarchy
#print axioms g91_range_bounds
#print axioms g91_cliff_ge_36000
#print axioms g91_cyclic_shift_invariant
#print axioms g91_reflection_invariant
#print axioms g91_unit_step_r0_exact
#print axioms g91_unit_step_r0_ge_180
#print axioms g91_cyclic_mixed_hessian_eq_2
#print axioms g91_nonadj_mixed_hessian_eq_0
#print axioms adaptr4j_hidden_rejection_strict
#print axioms reforge_conjunction_sound
#print axioms proteus_mismatch_implies_below_floor
#print axioms proteus_clean_eq_100

end ProofGateG91
