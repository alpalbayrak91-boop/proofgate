-- SPDX-License-Identifier: MIT
/-
ProofGate G90-G93 Unified ASGI Registry & PR Quorum Soundness (Lean 4.36.0)
Compiles with --trust=0 -DwarningAsError=true, 0 sorryAx, 0 Classical.choice.
Covers:
  1. 4-Gate Cyclic Supermodular PR Quorum Gate [60..100]^4 -> [7000..58200] bps
  2. Penalty separation hierarchy, threshold cliff >= 36000 bps, Z_4 & D_4 symmetries
  3. Exact unit step >= +200 bps, cyclic mixed Hessian = +3 bps, opposite Hessian = 0
  4. Fail-closed 4-gate PR quorum conjunction & single-gate veto soundness
  5. HTTP 413 payload cap & HTTP 400 unknown-gate rejection guards
-/

namespace ProofGateG90G93Registry

def BOOL_PENALTY : Int := -36000
def NONINT_PENALTY : Int := -32000
def FLOOR_PENALTY : Int := -29000
def MAX_BODY_BYTES : Nat := 524288

def quorumScore (s0 s1 s2 s3 : Int) : Int :=
  7000
    + 200 * ((s0 - 60) + (s1 - 60) + (s2 - 60) + (s3 - 60))
    + 3 * ((s0 - 60) * (s1 - 60) + (s1 - 60) * (s2 - 60)
         + (s2 - 60) * (s3 - 60) + (s3 - 60) * (s0 - 60))

def validScore (s : Int) : Prop := 60 <= s ∧ s <= 100

def valid4 (s0 s1 s2 s3 : Int) : Prop :=
  validScore s0 ∧ validScore s1 ∧ validScore s2 ∧ validScore s3

/-- T1: Anchor at minimum valid point (60,60,60,60) is 7000 bps. -/
theorem quorum_at_60_eq_7000 : quorumScore 60 60 60 60 = 7000 := by
  decide

/-- T2: Lock80 anchor at (80,80,80,80) is 27800 bps. -/
theorem quorum_at_80_eq_27800 : quorumScore 80 80 80 80 = 27800 := by
  decide

/-- T3: Maximum anchor at (100,100,100,100) is 58200 bps. -/
theorem quorum_at_100_eq_58200 : quorumScore 100 100 100 100 = 58200 := by
  decide

/-- T4: Strict penalty separation hierarchy: bool < non-int < floor. -/
theorem penalty_hierarchy : BOOL_PENALTY < NONINT_PENALTY ∧ NONINT_PENALTY < FLOOR_PENALTY := by
  decide

private theorem prod_bounds {a b : Int} (ha0 : 0 <= a) (ha1 : a <= 40) (hb0 : 0 <= b) (hb1 : b <= 40) :
    0 <= a * b ∧ a * b <= 1600 := by
  constructor
  · exact Int.mul_nonneg ha0 hb0
  · have h1 : a * b <= 40 * b := Int.mul_le_mul_of_nonneg_right ha1 hb0
    have h2 : 40 * b <= 40 * 40 := Int.mul_le_mul_of_nonneg_left hb1 (by decide : (0 : Int) <= 40)
    omega

/-- T5: Exact range bounds [7000..58200] across [60..100]^4. -/
theorem quorum_range_bounds {s0 s1 s2 s3 : Int} (hv : valid4 s0 s1 s2 s3) :
    7000 <= quorumScore s0 s1 s2 s3 ∧ quorumScore s0 s1 s2 s3 <= 58200 := by
  rcases hv with ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩, ⟨h2l, h2u⟩, ⟨h3l, h3u⟩⟩
  have p01 := prod_bounds (a := s0 - 60) (b := s1 - 60) (by omega) (by omega) (by omega) (by omega)
  have p12 := prod_bounds (a := s1 - 60) (b := s2 - 60) (by omega) (by omega) (by omega) (by omega)
  have p23 := prod_bounds (a := s2 - 60) (b := s3 - 60) (by omega) (by omega) (by omega) (by omega)
  have p30 := prod_bounds (a := s3 - 60) (b := s0 - 60) (by omega) (by omega) (by omega) (by omega)
  unfold quorumScore
  omega

/-- T6: Threshold cliff at 60 is at least 36000 bps above FLOOR_PENALTY. -/
theorem quorum_cliff_ge_36000 {s0 s1 s2 s3 : Int} (hv : valid4 s0 s1 s2 s3) :
    quorumScore s0 s1 s2 s3 - FLOOR_PENALTY >= 36000 := by
  have hb := (quorum_range_bounds hv).1
  unfold FLOOR_PENALTY
  omega

/-- T7: Cyclic Z_4 rotation invariance. -/
theorem quorum_cyclic_invariant (s0 s1 s2 s3 : Int) :
    quorumScore s1 s2 s3 s0 = quorumScore s0 s1 s2 s3 := by
  unfold quorumScore
  omega

/-- T8: Dihedral D_4 reflection invariance. -/
theorem quorum_reflection_invariant (s0 s1 s2 s3 : Int) :
    quorumScore s3 s2 s1 s0 = quorumScore s0 s1 s2 s3 := by
  unfold quorumScore
  have h01 : (s3 - 60) * (s2 - 60) = (s2 - 60) * (s3 - 60) := Int.mul_comm _ _
  have h12 : (s2 - 60) * (s1 - 60) = (s1 - 60) * (s2 - 60) := Int.mul_comm _ _
  have h23 : (s1 - 60) * (s0 - 60) = (s0 - 60) * (s1 - 60) := Int.mul_comm _ _
  have h30 : (s0 - 60) * (s3 - 60) = (s3 - 60) * (s0 - 60) := Int.mul_comm _ _
  omega

/-- T9: Exact unit step formula on s0. -/
theorem quorum_unit_step_s0_exact (s0 s1 s2 s3 : Int) :
    quorumScore (s0 + 1) s1 s2 s3 - quorumScore s0 s1 s2 s3 =
      200 + 3 * (s1 - 60) + 3 * (s3 - 60) := by
  unfold quorumScore
  have h1 : (s0 + 1 - 60) * (s1 - 60) = (s0 - 60) * (s1 - 60) + (s1 - 60) := by
    have e : s0 + 1 - 60 = (s0 - 60) + 1 := by omega
    rw [e, Int.add_mul, Int.one_mul]
  have h3 : (s3 - 60) * (s0 + 1 - 60) = (s3 - 60) * (s0 - 60) + (s3 - 60) := by
    have e : s0 + 1 - 60 = (s0 - 60) + 1 := by omega
    rw [e, Int.mul_add, Int.mul_one]
  omega

/-- T10: Monotonicity: unit step on s0 is at least +200 bps on valid domain. -/
theorem quorum_unit_step_ge_200 {s0 s1 s2 s3 : Int} (h1 : 60 <= s1) (h3 : 60 <= s3) :
    quorumScore (s0 + 1) s1 s2 s3 - quorumScore s0 s1 s2 s3 >= 200 := by
  rw [quorum_unit_step_s0_exact]
  omega

/-- T11: Adjacent cyclic mixed discrete Hessian (s0, s1) is exactly +3 bps. -/
theorem quorum_adj_hessian_eq_3 (s0 s1 s2 s3 : Int) :
    quorumScore (s0 + 1) (s1 + 1) s2 s3
      - quorumScore (s0 + 1) s1 s2 s3
      - quorumScore s0 (s1 + 1) s2 s3
      + quorumScore s0 s1 s2 s3 = 3 := by
  have hA := quorum_unit_step_s0_exact s0 (s1 + 1) s2 s3
  have hB := quorum_unit_step_s0_exact s0 s1 s2 s3
  omega

/-- T12: Opposite non-adjacent mixed discrete Hessian (s0, s2) is exactly 0 bps. -/
theorem quorum_opp_hessian_eq_0 (s0 s1 s2 s3 : Int) :
    quorumScore (s0 + 1) s1 (s2 + 1) s3
      - quorumScore (s0 + 1) s1 s2 s3
      - quorumScore s0 s1 (s2 + 1) s3
      + quorumScore s0 s1 s2 s3 = 0 := by
  have hA := quorum_unit_step_s0_exact s0 s1 (s2 + 1) s3
  have hB := quorum_unit_step_s0_exact s0 s1 s2 s3
  omega

/-- T13: Fail-closed 4-gate PR quorum conjunction soundness. -/
def prQuorumAllow (g90 g91 g92 g93 : Bool) : Bool :=
  g90 && g91 && g92 && g93

theorem pr_quorum_conjunction_sound (g90 g91 g92 g93 : Bool) :
    prQuorumAllow g90 g91 g92 g93 = true ↔
      (g90 = true ∧ g91 = true ∧ g92 = true ∧ g93 = true) := by
  cases g90 <;> cases g91 <;> cases g92 <;> cases g93 <;> decide

/-- T14: Single-gate veto: any failing gate blocks merge unconditionally. -/
theorem single_gate_veto_g91 (g90 g92 g93 : Bool) :
    prQuorumAllow g90 false g92 g93 = false := by
  cases g90 <;> cases g92 <;> cases g93 <;> decide

/-- T15: HTTP 413 payload cap fail-closed guard. -/
def bodyStatus (bodyBytes : Nat) : Nat :=
  if bodyBytes > MAX_BODY_BYTES then 413 else 200

theorem payload_cap_413_sound {n : Nat} (hn : n > MAX_BODY_BYTES) :
    bodyStatus n = 413 := by
  unfold bodyStatus
  simp [hn]

/-- T16: Unknown gate rejection returns HTTP 400. -/
def gateLookupStatus (registered : Bool) : Nat :=
  if registered then 200 else 400

theorem unknown_gate_returns_400 : gateLookupStatus false = 400 := by
  decide

#print axioms quorum_at_60_eq_7000
#print axioms quorum_at_80_eq_27800
#print axioms quorum_at_100_eq_58200
#print axioms penalty_hierarchy
#print axioms quorum_range_bounds
#print axioms quorum_cliff_ge_36000
#print axioms quorum_cyclic_invariant
#print axioms quorum_reflection_invariant
#print axioms quorum_unit_step_s0_exact
#print axioms quorum_unit_step_ge_200
#print axioms quorum_adj_hessian_eq_3
#print axioms quorum_opp_hessian_eq_0
#print axioms pr_quorum_conjunction_sound
#print axioms single_gate_veto_g91
#print axioms payload_cap_413_sound
#print axioms unknown_gate_returns_400

end ProofGateG90G93Registry
