/-!
ProofGate Gate 8.4: Formal Soundness of Hardened BRIAR RTS Unobserved-Parent
Martingale Variance, Unary Post-Absorption Rumination Penalty, Isometric Bipolar
[v_+; v_-] Antipodal Orthogonality, Depictive vs Propositional Separation, and
Zero-Dunder 6-Ring Supermodular Cloud Run Gate.

Package   : KOTA-K4-keremp309-202611290450
Work Item : IS-K4-G84-BRIAR-DEPICTIVE-CLOUDRUN-V84-20261129
Pure Init Lean 4.36.0 (0 sorryAx, 0 Classical.choice, 0 warnings under -DwarningAsError=true).
-/

namespace ProofGateG84

/-- 1. Scaled Doob martingale variance bound: 4 * p * (B - p) <= B^2. -/
theorem martingale_var_bound_scaled (p B : Int) : 4 * p * (B - p) <= B * B := by
  have hsq : 0 <= (B - 2 * p) * (B - 2 * p) := by
    rcases Int.le_total 0 (B - 2 * p) with hpos | hneg
    · exact Int.mul_nonneg hpos hpos
    · have h1 : 0 <= -(B - 2 * p) := Int.neg_nonneg_of_nonpos hneg
      have h2 : (-(B - 2 * p)) * (-(B - 2 * p)) = (B - 2 * p) * (B - 2 * p) := Int.neg_mul_neg _ _
      rw [← h2]
      exact Int.mul_nonneg h1 h1
  have hexp1 : (B - 2 * p) * (B - 2 * p) = B * B - 4 * (p * B) + 4 * (p * p) := by
    have a1 : (B - 2 * p) * (B - 2 * p) = B * (B - 2 * p) - (2 * p) * (B - 2 * p) := Int.sub_mul _ _ _
    have a2 : B * (B - 2 * p) = B * B - B * (2 * p) := Int.mul_sub _ _ _
    have a3 : (2 * p) * (B - 2 * p) = (2 * p) * B - (2 * p) * (2 * p) := Int.mul_sub _ _ _
    have a4 : B * (2 * p) = 2 * (p * B) := by
      rw [Int.mul_comm B (2 * p), Int.mul_assoc]
    have a5 : (2 * p) * B = 2 * (p * B) := Int.mul_assoc 2 p B
    have a6 : (2 * p) * (2 * p) = 4 * (p * p) := by
      have b1 : (2 * p) * (2 * p) = ((2 * p) * 2) * p := (Int.mul_assoc (2 * p) 2 p).symm
      have b2 : (2 * p) * 2 = 2 * (2 * p) := Int.mul_comm (2 * p) 2
      have b3 : 2 * (2 * p) = 4 * p := by omega
      rw [b1, b2, b3, Int.mul_assoc]
    omega
  have hexp2 : 4 * p * (B - p) = 4 * (p * B) - 4 * (p * p) := by
    have c1 : 4 * p * (B - p) = (4 * p) * B - (4 * p) * p := Int.mul_sub (4 * p) B p
    have c2 : (4 * p) * B = 4 * (p * B) := Int.mul_assoc 4 p B
    have c3 : (4 * p) * p = 4 * (p * p) := Int.mul_assoc 4 p p
    omega
  omega

/-- 2. G80-D2 Closure: Unobserved parent midpoint p = k on [0, 2k] attains maximal
    martingale variance k^2, strictly dominating buggy obs_pass_prob = 0 lock (0 < k^2). -/
theorem unobserved_parent_midpoint_dominates_zero_lock (k : Int) (hk : 0 < k) :
    0 < k * (2 * k - k) ∧ ∀ p : Int, p * (2 * k - p) <= k * (2 * k - k) := by
  constructor
  · have hsub : 2 * k - k = k := by omega
    rw [hsub]
    exact Int.mul_pos hk hk
  · intro p
    have hbound := martingale_var_bound_scaled p (2 * k)
    have hmid : (2 * k) * (2 * k) = 4 * (k * (2 * k - k)) := by
      have hsub : 2 * k - k = k := by omega
      rw [hsub]
      have m1 : (2 * k) * (2 * k) = ((2 * k) * 2) * k := (Int.mul_assoc (2 * k) 2 k).symm
      have m2 : (2 * k) * 2 = 2 * (2 * k) := Int.mul_comm (2 * k) 2
      have m4 : 2 * (2 * k) = 4 * k := by omega
      rw [m1, m2, m4, Int.mul_assoc]
    have lhs_eq : 4 * p * (2 * k - p) = 4 * (p * (2 * k - p)) := Int.mul_assoc 4 p (2 * k - p)
    omega

/-- Constructive kernel pattern-matched positive and negative ReLU parts (0 Classical.choice). -/
def posPart : Int → Int
  | Int.ofNat n => Int.ofNat n
  | Int.negSucc _ => 0

def negPart : Int → Int
  | Int.ofNat _ => 0
  | Int.negSucc n => Int.ofNat (n + 1)

/-- 3. G80-D3 Closure: Sibling-centered advantage on a unary chain (len=1) vanishes
    identically, whereas budget-excess rumination detector fires strictly (> 0). -/
def unarySiblingCenteredAdv (tokLen : Int) : Int := tokLen - tokLen

def unaryRuminationExcess (tokLen budget : Int) : Int := posPart (tokLen - budget)

theorem g80_d3_unary_rumination_separation (tokLen budget : Int) (hexcess : budget < tokLen) :
    unarySiblingCenteredAdv tokLen = 0 ∧ 0 < unaryRuminationExcess tokLen budget := by
  constructor
  · unfold unarySiblingCenteredAdv; omega
  · unfold unaryRuminationExcess
    cases hd : tokLen - budget with
    | ofNat n =>
      change 0 < Int.ofNat n
      omega
    | negSucc n =>
      omega

/-- 4. Sibling zero-sum conservation for 2-child branching post-absorption. -/
theorem suffix_adv_zero_sum_pair (x1 x2 : Int) :
    (2 * x1 - (x1 + x2)) + (2 * x2 - (x1 + x2)) = 0 := by
  omega

/-- 5. Sibling zero-sum conservation for 3-child branching post-absorption. -/
theorem suffix_adv_zero_sum_triple (x1 x2 x3 : Int) :
    (3 * x1 - (x1 + x2 + x3)) + (3 * x2 - (x1 + x2 + x3)) + (3 * x3 - (x1 + x2 + x3)) = 0 := by
  omega

/-- 6. Isometric norm preservation of bipolar lift: posPart(x)^2 + negPart(x)^2 = x^2. -/
theorem bipolar_lift_norm_sq_eq (x : Int) :
    posPart x * posPart x + negPart x * negPart x = x * x := by
  cases x with
  | ofNat n =>
    change Int.ofNat n * Int.ofNat n + 0 * 0 = Int.ofNat n * Int.ofNat n
    exact Int.add_zero _
  | negSucc n =>
    change 0 * 0 + Int.ofNat (n + 1) * Int.ofNat (n + 1) = Int.negSucc n * Int.negSucc n
    have hz : (0 : Int) * 0 + Int.ofNat (n + 1) * Int.ofNat (n + 1) =
        Int.ofNat (n + 1) * Int.ofNat (n + 1) := Int.zero_add _
    have hneg : Int.negSucc n = -(Int.ofNat (n + 1)) := rfl
    rw [hz, hneg, Int.neg_mul_neg]

/-- 7. G80-D4 Closure: Antipodal coordinate orthogonality under bipolar lift:
    posPart(x)*posPart(-x) + negPart(x)*negPart(-x) = 0. -/
theorem bipolar_antipodal_inner_zero (x : Int) :
    posPart x * posPart (-x) + negPart x * negPart (-x) = 0 := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => decide
    | succ m =>
      change Int.ofNat (Nat.succ m) * 0 + 0 * Int.ofNat (m + 1) = 0
      rw [Int.mul_zero, Int.zero_mul]
      rfl
  | negSucc n =>
    change 0 * Int.ofNat (Nat.succ n) + Int.ofNat (n + 1) * 0 = 0
    rw [Int.zero_mul, Int.mul_zero]
    rfl

/-- 8. G80-D4 Contrast Witness: At x = 1, v8.0 squared-dot kernel gives (-1)^2 = 1 (clone),
    whereas v8.4 bipolar kernel gives 0 (orthogonal antipodes -> VS_2 = 2). -/
theorem g80_d4_antipodal_witness_separation :
    ((1 : Int) * (-1)) * ((1 : Int) * (-1)) = 1 ∧
    posPart 1 * posPart (-1) + negPart 1 * negPart (-1) = 0 := by
  decide

/-- 9. Depictive vs Propositional scaled score separation (basis points). -/
def depictiveScoreBps (taintedRet totalRet dynOpsClamped3 litGuards staticLookups : Int) : Int :=
  if totalRet <= 0 then 0
  else
    posPart ((5500 * taintedRet) / totalRet + (4500 * dynOpsClamped3) / 3
             - (2200 * litGuards + 4500 * staticLookups))

theorem depictive_continuous_tariff_passes :
    depictiveScoreBps 1 1 3 0 0 = 10000 ∧ 5500 <= depictiveScoreBps 1 1 3 0 0 := by
  decide

/-- 10. Propositional Rashomon lookup & branch memorizers score 0 bps (< 5500 floor). -/
theorem propositional_rashomon_lookup_rejected :
    depictiveScoreBps 0 1 0 0 1 = 0 ∧ depictiveScoreBps 0 1 0 3 0 = 0 := by
  decide

/-- 11. Lineage Residual-IaI contraction: strict residual drop strictly lowers squared error. -/
theorem residual_iai_lineage_strict_improvement (errParent errChild : Int)
    (hc_nonneg : 0 <= errChild) (hstrict : errChild < errParent) :
    errChild * errChild < errParent * errParent := by
  have h_parent_pos : 0 < errParent := by omega
  have h1 : errChild * errChild <= errChild * errParent := by
    exact Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hstrict) hc_nonneg
  have h2 : errChild * errParent < errParent * errParent := by
    exact Int.mul_lt_mul_of_pos_right hstrict h_parent_pos
  omega

/-- 6-Ring Supermodular Pure-AST Cloud Run Gate over shifted coordinates d_i in [0..40]. -/
def g84Core (d0 d1 d2 d3 d4 d5 : Int) : Int :=
  6400 + 178 * (d0 + d1 + d2 + d3 + d4 + d5)
    + 2 * (d0 * d1 + d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d0)

def g84Sub60Veto : Int := -28500
def g84TypeSpoofVeto : Int := -34000

theorem g84_valid_min : g84Core 0 0 0 0 0 0 = 6400 := by decide

theorem g84_lock80 : g84Core 20 20 20 20 20 20 = 32560 := by decide

theorem g84_live_witness : g84Core 40 39 38 39 38 40 = 66304 := by decide

theorem g84_valid_max : g84Core 40 40 40 40 40 40 = 68320 := by decide

theorem g84_separation_cliff : g84Core 0 0 0 0 0 0 - g84Sub60Veto = 34900 := by decide

theorem g84_lower_bound (d0 d1 d2 d3 d4 d5 : Int)
    (h0 : 0 <= d0) (h1 : 0 <= d1) (h2 : 0 <= d2)
    (h3 : 0 <= d3) (h4 : 0 <= d4) (h5 : 0 <= d5) :
    6400 <= g84Core d0 d1 d2 d3 d4 d5 := by
  unfold g84Core
  have p01 : 0 <= d0 * d1 := Int.mul_nonneg h0 h1
  have p12 : 0 <= d1 * d2 := Int.mul_nonneg h1 h2
  have p23 : 0 <= d2 * d3 := Int.mul_nonneg h2 h3
  have p34 : 0 <= d3 * d4 := Int.mul_nonneg h3 h4
  have p45 : 0 <= d4 * d5 := Int.mul_nonneg h4 h5
  have p50 : 0 <= d5 * d0 := Int.mul_nonneg h5 h0
  omega

theorem g84_mono_d0 (d0 d1 d2 d3 d4 d5 : Int) (h1 : 0 <= d1) (h5 : 0 <= d5) :
    g84Core (d0 + 1) d1 d2 d3 d4 d5 - g84Core d0 d1 d2 d3 d4 d5 >= 178 := by
  unfold g84Core
  have e1 : (d0 + 1) * d1 = d0 * d1 + d1 := by rw [Int.add_mul, Int.one_mul]
  have e2 : d5 * (d0 + 1) = d5 * d0 + d5 := by rw [Int.mul_add, Int.mul_one]
  omega

theorem g84_hessian_01 (d0 d1 d2 d3 d4 d5 : Int) :
    g84Core (d0 + 1) (d1 + 1) d2 d3 d4 d5
    - g84Core (d0 + 1) d1 d2 d3 d4 d5
    - g84Core d0 (d1 + 1) d2 d3 d4 d5
    + g84Core d0 d1 d2 d3 d4 d5 = 2 := by
  unfold g84Core
  have h01 : (d0 + 1) * (d1 + 1) = d0 * d1 + d0 + d1 + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
  have h10 : (d0 + 1) * d1 = d0 * d1 + d1 := by rw [Int.add_mul, Int.one_mul]
  have h01b : d0 * (d1 + 1) = d0 * d1 + d0 := by rw [Int.mul_add, Int.mul_one]
  have h12 : (d1 + 1) * d2 = d1 * d2 + d2 := by rw [Int.add_mul, Int.one_mul]
  have h50 : d5 * (d0 + 1) = d5 * d0 + d5 := by rw [Int.mul_add, Int.mul_one]
  omega

theorem g84_hessian_12 (d0 d1 d2 d3 d4 d5 : Int) :
    g84Core d0 (d1 + 1) (d2 + 1) d3 d4 d5
    - g84Core d0 (d1 + 1) d2 d3 d4 d5
    - g84Core d0 d1 (d2 + 1) d3 d4 d5
    + g84Core d0 d1 d2 d3 d4 d5 = 2 := by
  unfold g84Core
  have h12 : (d1 + 1) * (d2 + 1) = d1 * d2 + d1 + d2 + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
  have h12a : (d1 + 1) * d2 = d1 * d2 + d2 := by rw [Int.add_mul, Int.one_mul]
  have h12b : d1 * (d2 + 1) = d1 * d2 + d1 := by rw [Int.mul_add, Int.mul_one]
  have h01 : d0 * (d1 + 1) = d0 * d1 + d0 := by rw [Int.mul_add, Int.mul_one]
  have h23 : (d2 + 1) * d3 = d2 * d3 + d3 := by rw [Int.add_mul, Int.one_mul]
  omega

theorem g84_hessian_23 (d0 d1 d2 d3 d4 d5 : Int) :
    g84Core d0 d1 (d2 + 1) (d3 + 1) d4 d5
    - g84Core d0 d1 (d2 + 1) d3 d4 d5
    - g84Core d0 d1 d2 (d3 + 1) d4 d5
    + g84Core d0 d1 d2 d3 d4 d5 = 2 := by
  unfold g84Core
  have h23 : (d2 + 1) * (d3 + 1) = d2 * d3 + d2 + d3 + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
  have h23a : (d2 + 1) * d3 = d2 * d3 + d3 := by rw [Int.add_mul, Int.one_mul]
  have h23b : d2 * (d3 + 1) = d2 * d3 + d2 := by rw [Int.mul_add, Int.mul_one]
  have h12 : d1 * (d2 + 1) = d1 * d2 + d1 := by rw [Int.mul_add, Int.mul_one]
  have h34 : (d3 + 1) * d4 = d3 * d4 + d4 := by rw [Int.add_mul, Int.one_mul]
  omega

theorem g84_hessian_34 (d0 d1 d2 d3 d4 d5 : Int) :
    g84Core d0 d1 d2 (d3 + 1) (d4 + 1) d5
    - g84Core d0 d1 d2 (d3 + 1) d4 d5
    - g84Core d0 d1 d2 d3 (d4 + 1) d5
    + g84Core d0 d1 d2 d3 d4 d5 = 2 := by
  unfold g84Core
  have h34 : (d3 + 1) * (d4 + 1) = d3 * d4 + d3 + d4 + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
  have h34a : (d3 + 1) * d4 = d3 * d4 + d4 := by rw [Int.add_mul, Int.one_mul]
  have h34b : d3 * (d4 + 1) = d3 * d4 + d3 := by rw [Int.mul_add, Int.mul_one]
  have h23 : d2 * (d3 + 1) = d2 * d3 + d2 := by rw [Int.mul_add, Int.mul_one]
  have h45 : (d4 + 1) * d5 = d4 * d5 + d5 := by rw [Int.add_mul, Int.one_mul]
  omega

theorem g84_hessian_45 (d0 d1 d2 d3 d4 d5 : Int) :
    g84Core d0 d1 d2 d3 (d4 + 1) (d5 + 1)
    - g84Core d0 d1 d2 d3 (d4 + 1) d5
    - g84Core d0 d1 d2 d3 d4 (d5 + 1)
    + g84Core d0 d1 d2 d3 d4 d5 = 2 := by
  unfold g84Core
  have h45 : (d4 + 1) * (d5 + 1) = d4 * d5 + d4 + d5 + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
  have h45a : (d4 + 1) * d5 = d4 * d5 + d5 := by rw [Int.add_mul, Int.one_mul]
  have h45b : d4 * (d5 + 1) = d4 * d5 + d4 := by rw [Int.mul_add, Int.mul_one]
  have h34 : d3 * (d4 + 1) = d3 * d4 + d3 := by rw [Int.mul_add, Int.mul_one]
  have h50 : (d5 + 1) * d0 = d5 * d0 + d0 := by rw [Int.add_mul, Int.one_mul]
  omega

theorem g84_hessian_50 (d0 d1 d2 d3 d4 d5 : Int) :
    g84Core (d0 + 1) d1 d2 d3 d4 (d5 + 1)
    - g84Core (d0 + 1) d1 d2 d3 d4 d5
    - g84Core d0 d1 d2 d3 d4 (d5 + 1)
    + g84Core d0 d1 d2 d3 d4 d5 = 2 := by
  unfold g84Core
  have h50 : (d5 + 1) * (d0 + 1) = d5 * d0 + d5 + d0 + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
  have h50a : (d5 + 1) * d0 = d5 * d0 + d0 := by rw [Int.add_mul, Int.one_mul]
  have h50b : d5 * (d0 + 1) = d5 * d0 + d5 := by rw [Int.mul_add, Int.mul_one]
  have h01 : (d0 + 1) * d1 = d0 * d1 + d1 := by rw [Int.add_mul, Int.one_mul]
  have h45 : d4 * (d5 + 1) = d4 * d5 + d4 := by rw [Int.mul_add, Int.mul_one]
  omega

#print axioms unobserved_parent_midpoint_dominates_zero_lock
#print axioms g80_d3_unary_rumination_separation
#print axioms bipolar_lift_norm_sq_eq
#print axioms bipolar_antipodal_inner_zero
#print axioms residual_iai_lineage_strict_improvement
#print axioms g84_lower_bound
#print axioms g84_hessian_01

end ProofGateG84
