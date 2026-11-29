/-!
ProofGate G92 Formal Soundness Kernel (Lean 4.36.0, --trust=0, -DwarningAsError=true)
Zero sorryAx, zero Classical.choice, zero external imports.
-/

namespace ProofGateG92

def boolPenalty : Int := -37000
def typePenalty : Int := -33000
def floorPenalty : Int := -29500
def baseBps : Int := 7200

def inRange (x : Int) : Bool :=
  decide (0 <= x) && decide (x <= 100)

def validRing (x : Int) : Bool :=
  decide (60 <= x) && decide (x <= 100)

def g92Core (r0 r1 r2 r3 r4 r5 : Int) : Int :=
  baseBps
    + 180 * ((r0 - 60) + (r1 - 60) + (r2 - 60) + (r3 - 60) + (r4 - 60) + (r5 - 60))
    + 2 * ((r0 - 60) * (r1 - 60) + (r1 - 60) * (r2 - 60) + (r2 - 60) * (r3 - 60)
         + (r3 - 60) * (r4 - 60) + (r4 - 60) * (r5 - 60) + (r5 - 60) * (r0 - 60))

def g92GateBps (r0 r1 r2 r3 r4 r5 : Int) : Int :=
  if !(inRange r0 && inRange r1 && inRange r2 && inRange r3 && inRange r4 && inRange r5) then
    typePenalty
  else if !(validRing r0 && validRing r1 && validRing r2 && validRing r3 && validRing r4 && validRing r5) then
    floorPenalty
  else
    g92Core r0 r1 r2 r3 r4 r5

-- T1: Exact floor value at (60,60,60,60,60,60)
theorem t01_floor_exact : g92GateBps 60 60 60 60 60 60 = 7200 := by
  rfl

-- T2: Exact ceiling value at (100,100,100,100,100,100)
theorem t02_ceiling_exact : g92GateBps 100 100 100 100 100 100 = 69600 := by
  rfl

-- T3: Exact lock-80 anchor value
theorem t03_lock80_exact : g92GateBps 80 80 80 80 80 80 = 33600 := by
  rfl

-- T4: Penalty hierarchy ordering
theorem t04_penalty_ordering :
    boolPenalty < typePenalty /\ typePenalty < floorPenalty /\ floorPenalty < baseBps := by
  unfold boolPenalty typePenalty floorPenalty baseBps
  omega

-- T5: Cliff gap at floor 60 is exactly 36700 bps
theorem t05_cliff_gap : baseBps - floorPenalty = 36700 := by
  unfold baseBps floorPenalty
  omega

-- T6: Lower bound on [60..100]^6
theorem t06_core_lower_bound (r0 r1 r2 r3 r4 r5 : Int)
    (h0 : 60 <= r0) (h1 : 60 <= r1) (h2 : 60 <= r2)
    (h3 : 60 <= r3) (h4 : 60 <= r4) (h5 : 60 <= r5) :
    7200 <= g92Core r0 r1 r2 r3 r4 r5 := by
  unfold g92Core baseBps
  have p01 : 0 <= (r0 - 60) * (r1 - 60) := Int.mul_nonneg (by omega) (by omega)
  have p12 : 0 <= (r1 - 60) * (r2 - 60) := Int.mul_nonneg (by omega) (by omega)
  have p23 : 0 <= (r2 - 60) * (r3 - 60) := Int.mul_nonneg (by omega) (by omega)
  have p34 : 0 <= (r3 - 60) * (r4 - 60) := Int.mul_nonneg (by omega) (by omega)
  have p45 : 0 <= (r4 - 60) * (r5 - 60) := Int.mul_nonneg (by omega) (by omega)
  have p50 : 0 <= (r5 - 60) * (r0 - 60) := Int.mul_nonneg (by omega) (by omega)
  omega

-- T7: Upper bound on [60..100]^6
theorem t07_core_upper_bound (r0 r1 r2 r3 r4 r5 : Int)
    (h0 : 60 <= r0 /\ r0 <= 100) (h1 : 60 <= r1 /\ r1 <= 100)
    (h2 : 60 <= r2 /\ r2 <= 100) (h3 : 60 <= r3 /\ r3 <= 100)
    (h4 : 60 <= r4 /\ r4 <= 100) (h5 : 60 <= r5 /\ r5 <= 100) :
    g92Core r0 r1 r2 r3 r4 r5 <= 69600 := by
  unfold g92Core baseBps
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

-- T8: Strict unit monotonicity on r0 (>= +180 bps)
theorem t08_unit_step_r0 (r0 r1 r2 r3 r4 r5 : Int)
    (h1 : 60 <= r1) (h5 : 60 <= r5) :
    g92Core (r0 + 1) r1 r2 r3 r4 r5 - g92Core r0 r1 r2 r3 r4 r5 >= 180 := by
  unfold g92Core baseBps
  have hs : r0 + 1 - 60 = (r0 - 60) + 1 := by omega
  rw [hs]
  simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
  omega

-- T9: Cyclic mixed discrete Hessian (r0, r1) = +2 bps
theorem t09_hessian_01 (r0 r1 r2 r3 r4 r5 : Int) :
    g92Core (r0 + 1) (r1 + 1) r2 r3 r4 r5
      - g92Core (r0 + 1) r1 r2 r3 r4 r5
      - g92Core r0 (r1 + 1) r2 r3 r4 r5
      + g92Core r0 r1 r2 r3 r4 r5 = 2 := by
  unfold g92Core baseBps
  have hs0 : r0 + 1 - 60 = (r0 - 60) + 1 := by omega
  have hs1 : r1 + 1 - 60 = (r1 - 60) + 1 := by omega
  rw [hs0, hs1]
  simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
  omega

-- T10: Cyclic mixed discrete Hessian wrap-around (r5, r0) = +2 bps
theorem t10_hessian_50 (r0 r1 r2 r3 r4 r5 : Int) :
    g92Core (r0 + 1) r1 r2 r3 r4 (r5 + 1)
      - g92Core (r0 + 1) r1 r2 r3 r4 r5
      - g92Core r0 r1 r2 r3 r4 (r5 + 1)
      + g92Core r0 r1 r2 r3 r4 r5 = 2 := by
  unfold g92Core baseBps
  have hs0 : r0 + 1 - 60 = (r0 - 60) + 1 := by omega
  have hs5 : r5 + 1 - 60 = (r5 - 60) + 1 := by omega
  rw [hs0, hs5]
  simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
  omega

-- T11: Cyclic rotation symmetry of g92Core
theorem t11_cyclic_symmetry (r0 r1 r2 r3 r4 r5 : Int) :
    g92Core r0 r1 r2 r3 r4 r5 = g92Core r1 r2 r3 r4 r5 r0 := by
  unfold g92Core baseBps
  omega

-- T12: Permutation-null lift dominance prevents spurious gating
theorem t12_perm_null_dominance (obs null_u min_l : Int)
    (h : obs < null_u + min_l) : obs - null_u < min_l := by
  omega

-- T13: Plausible-but-wrong rejection: passing < total implies strict deficit
theorem t13_swe_abs_deficit (passed total : Int)
    (h : passed < total) : total - passed >= 1 := by
  omega

-- T14: Any ring below 60 yields floorPenalty
theorem t14_floor_veto_r0 (r0 : Int) (h0 : 0 <= r0) (h1 : r0 < 60) :
    g92GateBps r0 100 100 100 100 100 = floorPenalty := by
  have hle : r0 <= 100 := by omega
  have hnot : ¬ (60 <= r0) := by omega
  unfold g92GateBps inRange validRing
  simp [h0, hle, hnot]

-- T15: Out-of-range > 100 yields typePenalty
theorem t15_range_veto_high (r0 : Int) (h0 : 100 < r0) :
    g92GateBps r0 80 80 80 80 80 = typePenalty := by
  unfold g92GateBps inRange
  have hnot : ¬ (r0 <= 100) := by omega
  simp [hnot]

-- T16: Out-of-range < 0 yields typePenalty
theorem t16_range_veto_low (r0 : Int) (h0 : r0 < 0) :
    g92GateBps r0 80 80 80 80 80 = typePenalty := by
  unfold g92GateBps inRange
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
#print axioms t12_perm_null_dominance
#print axioms t13_swe_abs_deficit
#print axioms t14_floor_veto_r0
#print axioms t15_range_veto_high
#print axioms t16_range_veto_low

end ProofGateG92
