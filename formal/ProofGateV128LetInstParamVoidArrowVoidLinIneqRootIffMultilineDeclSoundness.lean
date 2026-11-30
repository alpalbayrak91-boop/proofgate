/-!
ProofGate v12.8 Pure-Init Soundness Specification (Lean 4.36.0, 0 sorry, 0 warnings).
Closes V127-D1..D6 (V389..V394) + preserves K3 step-4 zero-dunder supermodular gate.
KURAL-3 compliant: 0 chr(36).
-/

namespace ProofGateV128

-- ============================================================================
-- Part 1: K3 Step-4 Zero-Dunder Supermodular Gate (bps)
-- ============================================================================

def gateBps (p o u1 u2 u3 : Int) : Int :=
  if o = 0 then -29000
  else if p = 0 then -26000
  else
    let q1 := u1 / 4
    let q2 := u2 / 4
    let q3 := u3 / 4
    4200 + 11 * u1 + 11 * u2 + 10 * u3 + q1 * q2 + q1 * q3 + q2 * q3

theorem t01_gate_min_pass : gateBps 1 1 0 0 0 = 4200 := by decide
theorem t02_gate_max_pass : gateBps 1 1 100 100 100 = 9275 := by decide
theorem t03_gate_policy_fail (u1 u2 u3 : Int) : gateBps 0 1 u1 u2 u3 = -26000 := by
  simp [gateBps]
theorem t04_gate_ood_fail (p u1 u2 u3 : Int) : gateBps p 0 u1 u2 u3 = -29000 := by
  simp [gateBps]
theorem t05_gate_sep_gap_policy : gateBps 1 1 0 0 0 - gateBps 0 1 100 100 100 = 30200 := by decide
theorem t06_gate_sep_gap_ood : gateBps 1 1 0 0 0 - gateBps 1 0 100 100 100 = 33200 := by decide

theorem t07_gate_pass_lower_bound (u1 u2 u3 : Nat) :
    4200 ≤ gateBps 1 1 (u1 : Int) (u2 : Int) (u3 : Int) := by
  simp only [gateBps]
  have hq1 : (0 : Int) ≤ (u1 : Int) / 4 := Int.ediv_nonneg (Int.natCast_nonneg u1) (by decide)
  have hq2 : (0 : Int) ≤ (u2 : Int) / 4 := Int.ediv_nonneg (Int.natCast_nonneg u2) (by decide)
  have hq3 : (0 : Int) ≤ (u3 : Int) / 4 := Int.ediv_nonneg (Int.natCast_nonneg u3) (by decide)
  have h12 : (0 : Int) ≤ ((u1 : Int) / 4) * ((u2 : Int) / 4) := Int.mul_nonneg hq1 hq2
  have h13 : (0 : Int) ≤ ((u1 : Int) / 4) * ((u3 : Int) / 4) := Int.mul_nonneg hq1 hq3
  have h23 : (0 : Int) ≤ ((u2 : Int) / 4) * ((u3 : Int) / 4) := Int.mul_nonneg hq2 hq3
  omega

theorem t08_gate_pass_upper_bound (u1 u2 u3 : Nat) (h1 : u1 ≤ 100) (h2 : u2 ≤ 100) (h3 : u3 ≤ 100) :
    gateBps 1 1 (u1 : Int) (u2 : Int) (u3 : Int) ≤ 9275 := by
  simp only [gateBps]
  have hq1_le : (u1 : Int) / 4 ≤ 25 := by omega
  have hq2_le : (u2 : Int) / 4 ≤ 25 := by omega
  have hq3_le : (u3 : Int) / 4 ≤ 25 := by omega
  have hq1_ge : (0 : Int) ≤ (u1 : Int) / 4 := by omega
  have hq2_ge : (0 : Int) ≤ (u2 : Int) / 4 := by omega
  have hq3_ge : (0 : Int) ≤ (u3 : Int) / 4 := by omega
  have hm12 : ((u1 : Int) / 4) * ((u2 : Int) / 4) ≤ 625 := by
    have := Int.mul_le_mul hq1_le hq2_le hq2_ge (by decide : (0 : Int) ≤ 25)
    omega
  have hm13 : ((u1 : Int) / 4) * ((u3 : Int) / 4) ≤ 625 := by
    have := Int.mul_le_mul hq1_le hq3_le hq3_ge (by decide : (0 : Int) ≤ 25)
    omega
  have hm23 : ((u2 : Int) / 4) * ((u3 : Int) / 4) ≤ 625 := by
    have := Int.mul_le_mul hq2_le hq3_le hq3_ge (by decide : (0 : Int) ≤ 25)
    omega
  omega

theorem t09_gate_step4_hessian_12 (u1 u2 u3 : Int) :
    gateBps 1 1 (u1 + 4) (u2 + 4) u3
    - gateBps 1 1 (u1 + 4) u2 u3
    - gateBps 1 1 u1 (u2 + 4) u3
    + gateBps 1 1 u1 u2 u3 = 1 := by
  simp only [gateBps]
  have h1 : (u1 + 4) / 4 = u1 / 4 + 1 := by omega
  have h2 : (u2 + 4) / 4 = u2 / 4 + 1 := by omega
  rw [h1, h2]
  generalize u1 / 4 = a; generalize u2 / 4 = b; generalize u3 / 4 = c
  have key : (a + 1) * (b + 1) = a * b + a + b + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
  have k1 : (a + 1) * b = a * b + b := by rw [Int.add_mul, Int.one_mul]
  have k2 : a * (b + 1) = a * b + a := by rw [Int.mul_add, Int.mul_one]
  have k3 : (a + 1) * c = a * c + c := by rw [Int.add_mul, Int.one_mul]
  have k4 : (b + 1) * c = b * c + c := by rw [Int.add_mul, Int.one_mul]
  omega

theorem t10_gate_step4_hessian_13 (u1 u2 u3 : Int) :
    gateBps 1 1 (u1 + 4) u2 (u3 + 4)
    - gateBps 1 1 (u1 + 4) u2 u3
    - gateBps 1 1 u1 u2 (u3 + 4)
    + gateBps 1 1 u1 u2 u3 = 1 := by
  simp only [gateBps]
  have h1 : (u1 + 4) / 4 = u1 / 4 + 1 := by omega
  have h3 : (u3 + 4) / 4 = u3 / 4 + 1 := by omega
  rw [h1, h3]
  generalize u1 / 4 = a; generalize u2 / 4 = b; generalize u3 / 4 = c
  have key : (a + 1) * (c + 1) = a * c + a + c + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
  have k1 : (a + 1) * b = a * b + b := by rw [Int.add_mul, Int.one_mul]
  have k2 : (a + 1) * c = a * c + c := by rw [Int.add_mul, Int.one_mul]
  have k3 : a * (c + 1) = a * c + a := by rw [Int.mul_add, Int.mul_one]
  have k4 : b * (c + 1) = b * c + b := by rw [Int.mul_add, Int.mul_one]
  omega

theorem t11_gate_step4_hessian_23 (u1 u2 u3 : Int) :
    gateBps 1 1 u1 (u2 + 4) (u3 + 4)
    - gateBps 1 1 u1 (u2 + 4) u3
    - gateBps 1 1 u1 u2 (u3 + 4)
    + gateBps 1 1 u1 u2 u3 = 1 := by
  simp only [gateBps]
  have h2 : (u2 + 4) / 4 = u2 / 4 + 1 := by omega
  have h3 : (u3 + 4) / 4 = u3 / 4 + 1 := by omega
  rw [h2, h3]
  generalize u1 / 4 = a; generalize u2 / 4 = b; generalize u3 / 4 = c
  have key : (b + 1) * (c + 1) = b * c + b + c + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
  have k1 : a * (b + 1) = a * b + a := by rw [Int.mul_add, Int.mul_one]
  have k2 : a * (c + 1) = a * c + a := by rw [Int.mul_add, Int.mul_one]
  have k3 : (b + 1) * c = b * c + c := by rw [Int.add_mul, Int.one_mul]
  have k4 : b * (c + 1) = b * c + b := by rw [Int.mul_add, Int.mul_one]
  omega

-- ============================================================================
-- Part 2: V389 — Local `let` Core Instance & Class-Extension Core Hijacking
-- ============================================================================

inductive HijackFormV128 where
  | letCoreInst
  | classExtCoreInst
  | classExtProjAttr
  | customClassInst
  | plainLetNat
  deriving DecidableEq

def isV389Rejected : HijackFormV128 → Bool
  | .letCoreInst => true
  | .classExtCoreInst => true
  | .classExtProjAttr => true
  | .customClassInst => false
  | .plainLetNat => false

theorem t12_v389_rejects_let_core_inst : isV389Rejected .letCoreInst = true := rfl
theorem t13_v389_rejects_class_ext_inst : isV389Rejected .classExtCoreInst = true := rfl
theorem t14_v389_rejects_class_ext_proj : isV389Rejected .classExtProjAttr = true := rfl
theorem t15_v389_accepts_custom_class : isV389Rejected .customClassInst = false := rfl
theorem t16_v389_accepts_plain_let : isV389Rejected .plainLetNat = false := rfl

-- ============================================================================
-- Part 3: V390 — Parameterized & Wrapper-Arg Uninhabited Inductives
-- ============================================================================

inductive VoidBox (α : Type) where
  | mk : False → VoidBox α

inductive VoidRecP (α : Type) where
  | step : VoidRecP α → VoidRecP α

inductive VoidProdArg where
  | mk : (Nat × Empty) → VoidProdArg

inductive VoidPProdArg where
  | mk : PProd Nat False → VoidPProdArg

inductive VoidIdArg where
  | mk : Id Empty → VoidIdArg

inductive InhabitedBox (α : Type) where
  | mk : α → InhabitedBox α

theorem t17_v390_param_void_box_empty {α : Type} (h : VoidBox α) : False := by
  cases h with | mk hf => exact hf

theorem t18_v390_param_void_rec_empty {α : Type} : VoidRecP α → False
  | .step x => t18_v390_param_void_rec_empty x

theorem t19_v390_prod_arg_empty (h : VoidProdArg) : False := by
  cases h with | mk p => exact Empty.elim p.2

theorem t20_v390_pprod_arg_empty (h : VoidPProdArg) : False := by
  cases h with | mk p => exact p.2

theorem t21_v390_id_arg_empty (h : VoidIdArg) : False := by
  cases h with | mk e => exact Empty.elim e

theorem t22_v390_inhabited_box_nonempty : Nonempty (InhabitedBox Nat) :=
  ⟨.mk 0⟩

-- ============================================================================
-- Part 4: V391 — Uninhabited Arrow Hypotheses & Prefix Relations / Negated Eq
-- ============================================================================

theorem t23_v391_true_arrow_false (h : True → False) : False := h trivial
theorem t24_v391_nat_arrow_empty (h : Nat → Empty) : False := Empty.elim (h 0)
theorem t25_v391_unit_arrow_false (h : Unit → False) : False := h ()
theorem t26_v391_punit_arrow_pempty (h : PUnit → PEmpty) : False := PEmpty.elim (h PUnit.unit)
theorem t27_v391_bool_arrow_false (h : Bool → False) : False := h true
theorem t28_v391_prefix_iff_contra (h : Iff True False) : False := h.mp trivial
theorem t29_v391_prefix_lt_contra (h : LT.lt (2 : Nat) 1) : False := by omega
theorem t30_v391_prefix_le_contra (h : LE.le (3 : Nat) 1) : False := by omega
theorem t31_v391_not_prefix_eq_refl {α : Sort u} (a : α) (h : Not (Eq a a)) : False := h rfl
theorem t32_v391_false_arrow_false_inhabited : False → False := fun h => h
theorem t33_v391_nat_arrow_nat_inhabited : Nonempty (Nat → Nat) := ⟨fun n => n⟩

-- ============================================================================
-- Part 5: V392 — Linear Inequality Cancellation & Nat Sub-Sum <= / = Contra
-- ============================================================================

theorem t34_v392_lin_ineq_cancel_nat (n : Nat) (h : 2 * n + 1 ≤ 2 * n) : False := by omega
theorem t35_v392_lin_ineq_cancel_int (x y : Int) (h : 3 * x + 2 * y + 1 ≤ 3 * x + 2 * y) : False := by omega
theorem t36_v392_lin_lt_cancel_int (x y : Int) (h : 2 * x - 3 * y < 2 * x - 3 * y) : False := by omega
theorem t37_v392_nat_sum_le_left (n m : Nat) (h : n + m + 1 ≤ n) : False := by omega
theorem t38_v392_nat_sum_eq_left (n m : Nat) (h : n + m + 1 = n) : False := by omega
theorem t39_v392_nat_weighted_sum_le (n m : Nat) (h : 2 * n + 3 * m + 1 ≤ 2 * n) : False := by omega
theorem t40_v392_lin_ineq_sat : ∃ x y : Int, 3 * x + 2 * y ≤ 3 * x + 2 * y + 1 :=
  ⟨0, 0, by decide⟩
theorem t41_v392_nat_sum_le_sat : ∃ n m : Nat, n + m ≤ n :=
  ⟨0, 0, by decide⟩

-- ============================================================================
-- Part 6: V393 — Extended _root_.* Core Qualifiers (Iff, PUnit, Unit, BitVec)
-- ============================================================================

theorem t42_v393_root_iff_contra (h : _root_.Iff True False) : False := h.mp trivial
theorem t43_v393_root_punit_arrow (h : _root_.PUnit → False) : False := h PUnit.unit
theorem t44_v393_root_unit_arrow (h : _root_.Unit → Empty) : False := Empty.elim (h ())

-- ============================================================================
-- Part 7: V394 — Multi-Line Declaration Header `lemma` Parameter Guard
-- ============================================================================

inductive MultilineLemmaState where
  | topLevelAfterAssign
  | topLevelAfterWhere
  | sameLineActiveHeader
  | multilineIndentedHeader
  deriving DecidableEq

def isCountedV394 : MultilineLemmaState → Bool
  | .topLevelAfterAssign => true
  | .topLevelAfterWhere => true
  | .sameLineActiveHeader => false
  | .multilineIndentedHeader => false

theorem t45_v394_counts_after_assign : isCountedV394 .topLevelAfterAssign = true := rfl
theorem t46_v394_counts_after_where : isCountedV394 .topLevelAfterWhere = true := rfl
theorem t47_v394_blocks_same_line_param : isCountedV394 .sameLineActiveHeader = false := rfl
theorem t48_v394_blocks_multiline_param : isCountedV394 .multilineIndentedHeader = false := rfl

def countClaimValid (claimed actual : Nat) : Bool :=
  decide (1 ≤ claimed ∧ claimed ≤ actual)

theorem t49_v394_rejects_inflated_claim (claimed actual : Nat) (h : actual < claimed) :
    countClaimValid claimed actual = false := by
  simp only [countClaimValid, decide_eq_false_iff_not]
  omega

theorem t50_v394_accepts_exact_claim (n : Nat) (h : 1 ≤ n) :
    countClaimValid n n = true := by
  simp only [countClaimValid, decide_eq_true_eq]
  omega

#print axioms t07_gate_pass_lower_bound
#print axioms t09_gate_step4_hessian_12
#print axioms t18_v390_param_void_rec_empty
#print axioms t20_v390_pprod_arg_empty
#print axioms t24_v391_nat_arrow_empty
#print axioms t31_v391_not_prefix_eq_refl
#print axioms t35_v392_lin_ineq_cancel_int
#print axioms t39_v392_nat_weighted_sum_le
#print axioms t42_v393_root_iff_contra
#print axioms t49_v394_rejects_inflated_claim

end ProofGateV128
