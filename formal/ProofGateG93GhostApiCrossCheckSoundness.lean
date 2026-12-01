-- SPDX-License-Identifier: MIT
/-!
ProofGate G93 Formal Soundness Kernel (Lean 4.36.0, --trust=0, -DwarningAsError=true)
Covers: 6-ring cyclic supermodular gate, CrossCheck tropical/Farkas potential bound,
GhostAPI-V bidirectional contract deficit, and AX CAFE(S) security-gate dominance.
Zero sorryAx, zero Classical.choice, zero external imports.
-/

namespace ProofGateG93

def boolPenalty : Int := -37500
def typePenalty : Int := -33500
def floorPenalty : Int := -29800
def baseBps : Int := 7400

def inRange (x : Int) : Bool :=
  decide (0 <= x) && decide (x <= 100)

def validRing (x : Int) : Bool :=
  decide (60 <= x) && decide (x <= 100)

def g93Core (r0 r1 r2 r3 r4 r5 : Int) : Int :=
  baseBps
    + 180 * ((r0 - 60) + (r1 - 60) + (r2 - 60) + (r3 - 60) + (r4 - 60) + (r5 - 60))
    + 2 * ((r0 - 60) * (r1 - 60) + (r1 - 60) * (r2 - 60) + (r2 - 60) * (r3 - 60)
         + (r3 - 60) * (r4 - 60) + (r4 - 60) * (r5 - 60) + (r5 - 60) * (r0 - 60))

def g93GateBps (r0 r1 r2 r3 r4 r5 : Int) : Int :=
  if !(inRange r0 && inRange r1 && inRange r2 && inRange r3 && inRange r4 && inRange r5) then
    typePenalty
  else if !(validRing r0 && validRing r1 && validRing r2 && validRing r3 && validRing r4 && validRing r5) then
    floorPenalty
  else
    g93Core r0 r1 r2 r3 r4 r5

-- T01: Exact floor value at (60,60,60,60,60,60)
theorem t01_floor_exact : g93GateBps 60 60 60 60 60 60 = 7400 := by
  rfl

-- T02: Exact ceiling value at (100,100,100,100,100,100)
theorem t02_ceiling_exact : g93GateBps 100 100 100 100 100 100 = 69800 := by
  rfl

-- T03: Exact lock-80 anchor value
theorem t03_lock80_exact : g93GateBps 80 80 80 80 80 80 = 33800 := by
  rfl

-- T04: Penalty hierarchy ordering
theorem t04_penalty_ordering :
    boolPenalty < typePenalty /\ typePenalty < floorPenalty /\ floorPenalty < baseBps := by
  unfold boolPenalty typePenalty floorPenalty baseBps
  omega

-- T05: Cliff gap at floor 60 is exactly 37200 bps
theorem t05_cliff_gap : baseBps - floorPenalty = 37200 := by
  unfold baseBps floorPenalty
  omega

-- T06: Lower bound on [60..100]^6
theorem t06_core_lower_bound (r0 r1 r2 r3 r4 r5 : Int)
    (h0 : 60 <= r0) (h1 : 60 <= r1) (h2 : 60 <= r2)
    (h3 : 60 <= r3) (h4 : 60 <= r4) (h5 : 60 <= r5) :
    7400 <= g93Core r0 r1 r2 r3 r4 r5 := by
  unfold g93Core baseBps
  have p01 : 0 <= (r0 - 60) * (r1 - 60) := Int.mul_nonneg (by omega) (by omega)
  have p12 : 0 <= (r1 - 60) * (r2 - 60) := Int.mul_nonneg (by omega) (by omega)
  have p23 : 0 <= (r2 - 60) * (r3 - 60) := Int.mul_nonneg (by omega) (by omega)
  have p34 : 0 <= (r3 - 60) * (r4 - 60) := Int.mul_nonneg (by omega) (by omega)
  have p45 : 0 <= (r4 - 60) * (r5 - 60) := Int.mul_nonneg (by omega) (by omega)
  have p50 : 0 <= (r5 - 60) * (r0 - 60) := Int.mul_nonneg (by omega) (by omega)
  omega

-- T07: Upper bound on [60..100]^6
theorem t07_core_upper_bound (r0 r1 r2 r3 r4 r5 : Int)
    (h0 : 60 <= r0 /\ r0 <= 100) (h1 : 60 <= r1 /\ r1 <= 100)
    (h2 : 60 <= r2 /\ r2 <= 100) (h3 : 60 <= r3 /\ r3 <= 100)
    (h4 : 60 <= r4 /\ r4 <= 100) (h5 : 60 <= r5 /\ r5 <= 100) :
    g93Core r0 r1 r2 r3 r4 r5 <= 69800 := by
  unfold g93Core baseBps
  have p01 : (r0 - 60) * (r1 - 60) <= 40 * 40 :=
    Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have p12 : (r1 - 60) * (r2 - 60) <= 40 * 40 :=
    Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have p23 : (r2 - 60) * (r3 - 60) <= 40 * 40 :=
    Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have p34 : (r3 - 60) * (r4 - 60) <= 40 * 40 :=
    Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have p45 : (r4 - 60) * (r5 - 60) <= 40 * 40 :=
    Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have p50 : (r5 - 60) * (r0 - 60) <= 40 * 40 :=
    Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  omega

-- T08: Strict unit monotonicity on r0 (>= +180 bps)
theorem t08_unit_step_r0 (r0 r1 r2 r3 r4 r5 : Int)
    (h1 : 60 <= r1) (h5 : 60 <= r5) :
    g93Core (r0 + 1) r1 r2 r3 r4 r5 - g93Core r0 r1 r2 r3 r4 r5 >= 180 := by
  unfold g93Core baseBps
  have hs : r0 + 1 - 60 = (r0 - 60) + 1 := by omega
  rw [hs]
  simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
  omega

-- T09: Cyclic mixed discrete Hessian (r0, r1) = +2 bps
theorem t09_hessian_01 (r0 r1 r2 r3 r4 r5 : Int) :
    g93Core (r0 + 1) (r1 + 1) r2 r3 r4 r5
      - g93Core (r0 + 1) r1 r2 r3 r4 r5
      - g93Core r0 (r1 + 1) r2 r3 r4 r5
      + g93Core r0 r1 r2 r3 r4 r5 = 2 := by
  unfold g93Core baseBps
  have hs0 : r0 + 1 - 60 = (r0 - 60) + 1 := by omega
  have hs1 : r1 + 1 - 60 = (r1 - 60) + 1 := by omega
  rw [hs0, hs1]
  simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
  omega

-- T10: Cyclic mixed discrete Hessian wrap-around (r5, r0) = +2 bps
theorem t10_hessian_50 (r0 r1 r2 r3 r4 r5 : Int) :
    g93Core (r0 + 1) r1 r2 r3 r4 (r5 + 1)
      - g93Core (r0 + 1) r1 r2 r3 r4 r5
      - g93Core r0 r1 r2 r3 r4 (r5 + 1)
      + g93Core r0 r1 r2 r3 r4 r5 = 2 := by
  unfold g93Core baseBps
  have hs0 : r0 + 1 - 60 = (r0 - 60) + 1 := by omega
  have hs5 : r5 + 1 - 60 = (r5 - 60) + 1 := by omega
  rw [hs0, hs5]
  simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
  omega

-- T11: Cyclic rotation symmetry of g93Core
theorem t11_cyclic_symmetry (r0 r1 r2 r3 r4 r5 : Int) :
    g93Core r0 r1 r2 r3 r4 r5 = g93Core r1 r2 r3 r4 r5 r0 := by
  unfold g93Core baseBps
  omega

-- T12: CrossCheck 2-step telescoping potential soundness (Phi2 + c1 + c2 <= Phi0)
theorem t12_crosscheck_telescope (phi0 phi1 phi2 c1 c2 : Int)
    (h1 : phi1 + c1 <= phi0) (h2 : phi2 + c2 <= phi1) (hnn : 0 <= phi2) :
    c1 + c2 <= phi0 := by
  omega

-- T13: CrossCheck tropical (max,+) branch envelope dominates both branches
theorem t13_tropical_branch_envelope (c_seq b1 b2 budget : Int)
    (h : c_seq + max b1 b2 <= budget) :
    c_seq + b1 <= budget /\ c_seq + b2 <= budget := by
  omega

-- T14: GhostAPI-V bidirectional contract: any forbidden legacy usage or missing target yields non-zero violation
theorem t14_ghostapi_violation (req_miss forb_pres : Int)
    (h1 : 0 <= req_miss) (h2 : 0 <= forb_pres) (h3 : 1 <= req_miss \/ 1 <= forb_pres) :
    1 <= req_miss + forb_pres := by
  omega

-- T15: AX CAFE(S) security veto (r2 = 0) forces floorPenalty regardless of other 100s
theorem t15_ax_security_veto :
    g93GateBps 100 100 0 100 100 100 = floorPenalty := by
  rfl

-- T16: Any ring below 60 yields floorPenalty
theorem t16_floor_veto_r0 (r0 : Int) (h0 : 0 <= r0) (h1 : r0 < 60) :
    g93GateBps r0 100 100 100 100 100 = floorPenalty := by
  have hle : r0 <= 100 := by omega
  have hnot : ¬ (60 <= r0) := by omega
  unfold g93GateBps inRange validRing
  simp [h0, hle, hnot]

-- T17: Out-of-range > 100 yields typePenalty
theorem t17_range_veto_high (r0 : Int) (h0 : 100 < r0) :
    g93GateBps r0 80 80 80 80 80 = typePenalty := by
  unfold g93GateBps inRange
  have hnot : ¬ (r0 <= 100) := by omega
  simp [hnot]

-- T18: Out-of-range < 0 yields typePenalty
theorem t18_range_veto_low (r0 : Int) (h0 : r0 < 0) :
    g93GateBps r0 80 80 80 80 80 = typePenalty := by
  unfold g93GateBps inRange
  have hnot : ¬ (0 <= r0) := by omega
  simp [hnot]

#print axioms t01_floor_exact
#print axioms t02_ceiling_exact
#print axioms t03_lock80_exact
#print axioms t04_penalty_ordering
#print axioms t05_cliff_gap
#print axioms t06_core_lower_bound
#print axioms t07_core_upper_bound
#print axioms t08_unit_step_r0
#print axioms t09_hessian_01
#print axioms t10_hessian_50
#print axioms t11_cyclic_symmetry
#print axioms t12_crosscheck_telescope
#print axioms t13_tropical_branch_envelope
#print axioms t14_ghostapi_violation
#print axioms t15_ax_security_veto
#print axioms t16_floor_veto_r0
#print axioms t17_range_veto_high
#print axioms t18_range_veto_low

end ProofGateG93
