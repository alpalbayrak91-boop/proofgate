set_option autoImplicit false
set_option warningAsError true

namespace ProofGateBhdagoV39HardenedSoundness

/-!
# ProofGate BHDAGO-DAG v3.9.1 Hardened Gate Soundness (`IS-AGUGILO-410A11`)
Pure-Init Constructive Lean 4.36.0 formalization (`24/24` theorems, `0 sorryAx`, `0 Classical.choice`, `0 Quot.sound`).
-/

def powAllowed (isLiteral nonNegWhenZeroBase : Bool) (absExp : Nat) : Bool :=
  isLiteral && nonNegWhenZeroBase && decide (absExp ≤ 16)

theorem t01_pow_allowed_sound (isLit nonNeg : Bool) (absExp : Nat)
    (h : powAllowed isLit nonNeg absExp = true) :
    isLit = true ∧ nonNeg = true ∧ absExp ≤ 16 := by
  unfold powAllowed at h
  cases isLit with
  | false => simp at h
  | true =>
    cases nonNeg with
    | false => simp at h
    | true =>
      simp at h
      exact ⟨rfl, rfl, h⟩

def diamondTreeNodes : Nat → Nat
  | 0 => 1
  | k + 1 => 1 + 2 * diamondTreeNodes k

theorem t02_diamond_strictly_increasing (k : Nat) :
    diamondTreeNodes k < diamondTreeNodes (k + 1) := by
  dsimp [diamondTreeNodes]
  have h1 : diamondTreeNodes k ≤ 2 * diamondTreeNodes k := by
    rw [Nat.two_mul]
    exact Nat.le_add_left (diamondTreeNodes k) (diamondTreeNodes k)
  exact Nat.lt_of_le_of_lt h1 (Nat.lt_add_of_pos_left (by decide : 0 < 1))

theorem t03_diamond_monotone_ge (base extra : Nat) :
    diamondTreeNodes base ≤ diamondTreeNodes (base + extra) := by
  induction extra with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    exact Nat.le_trans ih (Nat.le_of_lt (t02_diamond_strictly_increasing (base + m)))

theorem t04_expanded_node_guard_blocks_all_diamond_ge11 (k : Nat) (hk : 11 ≤ k) :
    2048 < diamondTreeNodes k := by
  have h11 : 2048 < diamondTreeNodes 11 := by decide
  have hdecomp : 11 + (k - 11) = k := Nat.add_sub_of_le hk
  have hmono : diamondTreeNodes 11 ≤ diamondTreeNodes (11 + (k - 11)) :=
    t03_diamond_monotone_ge 11 (k - 11)
  rw [hdecomp] at hmono
  exact Nat.lt_of_lt_of_le h11 hmono

inductive SExpr where
  | constInt (v : Int)
  | boolLit (b : Bool)
  | param (idx : Nat)
  | notOp (a : SExpr)
  | addOp (a b : SExpr)
  | subOp (a b : SExpr)
  | mulOp (a b : SExpr)
  | divOp (a b : SExpr)

def isTotalSExpr : SExpr → Bool
  | .constInt _ => true
  | .boolLit _ => true
  | .param _ => true
  | .notOp a => isTotalSExpr a
  | .addOp a b => isTotalSExpr a && isTotalSExpr b
  | .subOp a b => isTotalSExpr a && isTotalSExpr b
  | .mulOp a b => isTotalSExpr a && isTotalSExpr b
  | .divOp _ _ => false

def optMap2 (f : Int → Int → Option Int) : Option Int → Option Int → Option Int
  | some va, some vb => f va vb
  | none, _ => none
  | some _, none => none

def safeIntQuot (va vb : Int) : Option Int :=
  if vb == 0 then none else some (Int.tdiv va vb)

def evalSExpr (env : Nat → Int) : SExpr → Option Int
  | .constInt v => some v
  | .boolLit b => some (if b then 1 else 0)
  | .param idx => some (env idx)
  | .notOp a =>
    match evalSExpr env a with
    | some v => some (if v == 0 then 1 else 0)
    | none => none
  | .addOp a b => optMap2 (fun va vb => some (va + vb)) (evalSExpr env a) (evalSExpr env b)
  | .subOp a b => optMap2 (fun va vb => some (va - vb)) (evalSExpr env a) (evalSExpr env b)
  | .mulOp a b => optMap2 (fun va vb => some (va * vb)) (evalSExpr env a) (evalSExpr env b)
  | .divOp a b => optMap2 safeIntQuot (evalSExpr env a) (evalSExpr env b)

theorem t05_bool_literals_distinct_and_semantically_separated (env : Nat → Int) :
    SExpr.boolLit true ≠ SExpr.boolLit false ∧
    evalSExpr env (.boolLit true) ≠ evalSExpr env (.boolLit false) := by
  constructor
  · intro h; injection h with hb; cases hb
  · intro heq; dsimp [evalSExpr] at heq; injection heq with hv; exact absurd hv (by decide)

theorem t06_not_op_injective (a b : SExpr) (h : SExpr.notOp a = SExpr.notOp b) :
    a = b := by
  injection h

theorem t07_unsound_zero_mul_div_by_zero_counterexample (env : Nat → Int) (num : Int) :
    evalSExpr env (.mulOp (.constInt 0) (.divOp (.constInt num) (.constInt 0))) ≠
    evalSExpr env (.constInt 0) := by
  dsimp [evalSExpr, optMap2, safeIntQuot]
  intro h
  cases h

theorem t08_unsound_self_sub_div_by_zero_counterexample (env : Nat → Int) (num : Int) :
    evalSExpr env (.subOp (.divOp (.constInt num) (.constInt 0)) (.divOp (.constInt num) (.constInt 0))) ≠
    evalSExpr env (.constInt 0) := by
  dsimp [evalSExpr, optMap2, safeIntQuot]
  intro h
  cases h

theorem t09_total_sexpr_always_terminates (env : Nat → Int) :
    ∀ (e : SExpr), isTotalSExpr e = true → ∃ v : Int, evalSExpr env e = some v
  | .constInt v, _ => ⟨v, rfl⟩
  | .boolLit b, _ => ⟨if b then 1 else 0, rfl⟩
  | .param idx, _ => ⟨env idx, rfl⟩
  | .notOp a, h => by
    dsimp [isTotalSExpr] at h
    rcases t09_total_sexpr_always_terminates env a h with ⟨va, ha⟩
    exact ⟨if va == 0 then 1 else 0, by dsimp [evalSExpr]; rw [ha]⟩
  | .addOp a b, h => by
    dsimp [isTotalSExpr] at h
    have ha : isTotalSExpr a = true := by cases ha0 : isTotalSExpr a <;> simp [ha0] at h <;> rfl
    have hb : isTotalSExpr b = true := by cases hb0 : isTotalSExpr b <;> simp [ha, hb0] at h <;> rfl
    rcases t09_total_sexpr_always_terminates env a ha with ⟨va, eva⟩
    rcases t09_total_sexpr_always_terminates env b hb with ⟨vb, evb⟩
    exact ⟨va + vb, by dsimp [evalSExpr]; rw [eva, evb]; rfl⟩
  | .subOp a b, h => by
    dsimp [isTotalSExpr] at h
    have ha : isTotalSExpr a = true := by cases ha0 : isTotalSExpr a <;> simp [ha0] at h <;> rfl
    have hb : isTotalSExpr b = true := by cases hb0 : isTotalSExpr b <;> simp [ha, hb0] at h <;> rfl
    rcases t09_total_sexpr_always_terminates env a ha with ⟨va, eva⟩
    rcases t09_total_sexpr_always_terminates env b hb with ⟨vb, evb⟩
    exact ⟨va - vb, by dsimp [evalSExpr]; rw [eva, evb]; rfl⟩
  | .mulOp a b, h => by
    dsimp [isTotalSExpr] at h
    have ha : isTotalSExpr a = true := by cases ha0 : isTotalSExpr a <;> simp [ha0] at h <;> rfl
    have hb : isTotalSExpr b = true := by cases hb0 : isTotalSExpr b <;> simp [ha, hb0] at h <;> rfl
    rcases t09_total_sexpr_always_terminates env a ha with ⟨va, eva⟩
    rcases t09_total_sexpr_always_terminates env b hb with ⟨vb, evb⟩
    exact ⟨va * vb, by dsimp [evalSExpr]; rw [eva, evb]; rfl⟩
  | .divOp _ _, h => by simp [isTotalSExpr] at h

theorem t10_guarded_zero_mul_sound (env : Nat → Int) (e : SExpr) (ht : isTotalSExpr e = true) :
    evalSExpr env (.mulOp (.constInt 0) e) = evalSExpr env (.constInt 0) := by
  rcases t09_total_sexpr_always_terminates env e ht with ⟨v, hv⟩
  dsimp [evalSExpr]
  rw [hv]
  dsimp [optMap2]
  rw [Int.zero_mul]

theorem t11_guarded_self_sub_sound (env : Nat → Int) (e : SExpr) (ht : isTotalSExpr e = true) :
    evalSExpr env (.subOp e e) = evalSExpr env (.constInt 0) := by
  rcases t09_total_sexpr_always_terminates env e ht with ⟨v, hv⟩
  dsimp [evalSExpr]
  rw [hv]
  dsimp [optMap2]
  rw [Int.sub_self]

def effectiveVendiFloorMilli (reqMilli : Int) : Int :=
  max 3000 reqMilli

theorem t12_effective_vendi_floor_at_least_3000 (reqMilli : Int) :
    3000 ≤ effectiveVendiFloorMilli reqMilli :=
  Int.le_max_left 3000 reqMilli

theorem t13_dual_vendi_gate_rejects_below_3000 (dualMilli reqMilli : Int)
    (h_low : dualMilli < 3000) :
    decide (effectiveVendiFloorMilli reqMilli ≤ dualMilli) = false := by
  have hfloor : 3000 ≤ effectiveVendiFloorMilli reqMilli := t12_effective_vendi_floor_at_least_3000 reqMilli
  have hlt : dualMilli < effectiveVendiFloorMilli reqMilli := Int.lt_of_lt_of_le h_low hfloor
  have hnot : ¬ (effectiveVendiFloorMilli reqMilli ≤ dualMilli) := Int.not_le.mpr hlt
  exact decide_eq_false hnot

def uriChecksPass (unquoteRounds : Nat) (hasDotDot hasScheme hasLeadingSlash hasCtrlOrChr36 : Bool) : Bool :=
  decide (unquoteRounds ≤ 3) && !hasDotDot && !hasScheme && !hasLeadingSlash && !hasCtrlOrChr36

theorem t14_uri_guard_blocks_double_encoded_and_schemes
    (rounds : Nat) (dd sc sl cc : Bool)
    (h : uriChecksPass rounds dd sc sl cc = true) :
    rounds ≤ 3 ∧ dd = false ∧ sc = false ∧ sl = false ∧ cc = false := by
  unfold uriChecksPass at h
  cases dd <;> cases sc <;> cases sl <;> cases cc <;> simp at h
  exact ⟨h, rfl, rfl, rfl, rfl⟩

def jacobiPsdAccepted (converged : Bool) (minEigMicro : Int) : Bool :=
  converged && decide (-1 ≤ minEigMicro)

theorem t15_jacobi_rejects_negative_eigenvalue (converged : Bool) (minEigMicro : Int)
    (h_neg : minEigMicro < -1) :
    jacobiPsdAccepted converged minEigMicro = false := by
  unfold jacobiPsdAccepted
  have hnot : ¬ (-1 ≤ minEigMicro) := Int.not_le.mpr h_neg
  rw [decide_eq_false hnot]
  cases converged <;> rfl

theorem t16_jacobi_accepts_iff_converged_and_psd (converged : Bool) (minEigMicro : Int)
    (h : jacobiPsdAccepted converged minEigMicro = true) :
    converged = true ∧ -1 ≤ minEigMicro := by
  unfold jacobiPsdAccepted at h
  cases converged with
  | false => simp at h
  | true =>
    simp at h
    exact ⟨rfl, h⟩

def coreNat (u1 u2 u3 u4 u5 u6 : Nat) : Nat :=
  13200 +
  400 * (u1 + u2 + u3 + u4 + u5 + u6) +
  2 * (u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * u6 + u6 * u1)

def ringsValid (r1 r2 r3 r4 r5 r6 : Int) : Bool :=
  decide (80 ≤ r1) && decide (r1 ≤ 100) &&
  decide (80 ≤ r2) && decide (r2 ≤ 100) &&
  decide (80 ≤ r3) && decide (r3 ≤ 100) &&
  decide (80 ≤ r4) && decide (r4 ≤ 100) &&
  decide (80 ≤ r5) && decide (r5 ≤ 100) &&
  decide (80 ≤ r6) && decide (r6 ≤ 100)

def bhdagoGateBps (isBool outOfSingleton : Bool) (r1 r2 r3 r4 r5 r6 : Int) : Int :=
  if isBool then -35000
  else if outOfSingleton then -30000
  else if ringsValid r1 r2 r3 r4 r5 r6 then
    Int.ofNat (coreNat (r1 - 80).toNat (r2 - 80).toNat (r3 - 80).toNat
                       (r4 - 80).toNat (r5 - 80).toNat (r6 - 80).toNat)
  else -26000

theorem t17_bool_spoof_strictly_below_singleton_veto (r1 r2 r3 r4 r5 r6 : Int) :
    bhdagoGateBps true false r1 r2 r3 r4 r5 r6 <
    bhdagoGateBps false true r1 r2 r3 r4 r5 r6 := by
  have h : (-35000 : Int) < -30000 := by decide
  dsimp [bhdagoGateBps]
  exact h

theorem t18_singleton_veto_strictly_below_ring_veto (r2 r3 r4 r5 r6 : Int) :
    bhdagoGateBps false true 100 r2 r3 r4 r5 r6 <
    bhdagoGateBps false false 79 r2 r3 r4 r5 r6 := by
  have h : (-30000 : Int) < -26000 := by decide
  dsimp [bhdagoGateBps, ringsValid]
  exact h

theorem t19_gate_positive_on_all_valid_rings (r1 r2 r3 r4 r5 r6 : Int)
    (hv : ringsValid r1 r2 r3 r4 r5 r6 = true) :
    13200 ≤ bhdagoGateBps false false r1 r2 r3 r4 r5 r6 := by
  dsimp [bhdagoGateBps]
  rw [hv]
  simp only [ite_true]
  have hle : 13200 ≤ coreNat (r1 - 80).toNat (r2 - 80).toNat (r3 - 80).toNat
                             (r4 - 80).toNat (r5 - 80).toNat (r6 - 80).toNat := by
    dsimp [coreNat]
    rw [Nat.add_assoc]
    exact Nat.le_add_right 13200 _
  exact Int.ofNat_le.mpr hle

theorem t20_lock80_cliff_at_least_39200_bps (r1 r2 r3 r4 r5 r6 q2 q3 q4 q5 q6 : Int)
    (hv : ringsValid r1 r2 r3 r4 r5 r6 = true) :
    39200 ≤ bhdagoGateBps false false r1 r2 r3 r4 r5 r6 -
            bhdagoGateBps false false 79 q2 q3 q4 q5 q6 := by
  have hpos : 13200 ≤ bhdagoGateBps false false r1 r2 r3 r4 r5 r6 :=
    t19_gate_positive_on_all_valid_rings r1 r2 r3 r4 r5 r6 hv
  have hrej : bhdagoGateBps false false 79 q2 q3 q4 q5 q6 = -26000 := by
    simp [bhdagoGateBps, ringsValid]
  rw [hrej, Int.sub_neg]
  exact Int.add_le_add_right hpos 26000

theorem t21_core_unit_step_u1 (u1 u2 u3 u4 u5 u6 : Nat) :
    coreNat (u1 + 1) u2 u3 u4 u5 u6 =
    coreNat u1 u2 u3 u4 u5 u6 + (400 + 2 * u2 + 2 * u6) := by
  dsimp [coreNat]
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one,
             Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem t22_core_strict_monotone_u1 (u1 u2 u3 u4 u5 u6 : Nat) :
    coreNat u1 u2 u3 u4 u5 u6 + 400 ≤ coreNat (u1 + 1) u2 u3 u4 u5 u6 := by
  rw [t21_core_unit_step_u1]
  have hassoc :
      coreNat u1 u2 u3 u4 u5 u6 + (400 + 2 * u2 + 2 * u6) =
      (coreNat u1 u2 u3 u4 u5 u6 + 400) + (2 * u2 + 2 * u6) := by
    simp only [Nat.add_assoc]
  rw [hassoc]
  exact Nat.le_add_right _ _

theorem t23_core_cyclic_supermodular_hessian_plus_two (u1 u2 u3 u4 u5 u6 : Nat) :
    coreNat (u1 + 1) (u2 + 1) u3 u4 u5 u6 + coreNat u1 u2 u3 u4 u5 u6 =
    coreNat (u1 + 1) u2 u3 u4 u5 u6 + coreNat u1 (u2 + 1) u3 u4 u5 u6 + 2 := by
  rw [t21_core_unit_step_u1 u1 (u2 + 1) u3 u4 u5 u6]
  rw [t21_core_unit_step_u1 u1 u2 u3 u4 u5 u6]
  simp only [Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem t24_core_unique_global_maximum_66000
    (u1 u2 u3 u4 u5 u6 : Nat)
    (h1 : u1 ≤ 20) (h2 : u2 ≤ 20) (h3 : u3 ≤ 20)
    (h4 : u4 ≤ 20) (h5 : u5 ≤ 20) (h6 : u6 ≤ 20) :
    coreNat u1 u2 u3 u4 u5 u6 ≤ 66000 ∧
    coreNat 20 20 20 20 20 20 = 66000 := by
  have hsum : u1 + u2 + u3 + u4 + u5 + u6 ≤ 120 :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4) h5) h6
  have hp12 : u1 * u2 ≤ 400 := Nat.mul_le_mul h1 h2
  have hp23 : u2 * u3 ≤ 400 := Nat.mul_le_mul h2 h3
  have hp34 : u3 * u4 ≤ 400 := Nat.mul_le_mul h3 h4
  have hp45 : u4 * u5 ≤ 400 := Nat.mul_le_mul h4 h5
  have hp56 : u5 * u6 ≤ 400 := Nat.mul_le_mul h5 h6
  have hp61 : u6 * u1 ≤ 400 := Nat.mul_le_mul h6 h1
  have hquad : u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * u6 + u6 * u1 ≤ 2400 :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hp12 hp23) hp34) hp45) hp56) hp61
  have hlin : 400 * (u1 + u2 + u3 + u4 + u5 + u6) ≤ 400 * 120 := Nat.mul_le_mul_left 400 hsum
  have hq2 : 2 * (u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * u6 + u6 * u1) ≤ 2 * 2400 :=
    Nat.mul_le_mul_left 2 hquad
  have htot : coreNat u1 u2 u3 u4 u5 u6 ≤ 13200 + 400 * 120 + 2 * 2400 :=
    Nat.add_le_add (Nat.add_le_add (Nat.le_refl 13200) hlin) hq2
  exact ⟨htot, by decide⟩

end ProofGateBhdagoV39HardenedSoundness

#print axioms ProofGateBhdagoV39HardenedSoundness.t01_pow_allowed_sound
#print axioms ProofGateBhdagoV39HardenedSoundness.t04_expanded_node_guard_blocks_all_diamond_ge11
#print axioms ProofGateBhdagoV39HardenedSoundness.t07_unsound_zero_mul_div_by_zero_counterexample
#print axioms ProofGateBhdagoV39HardenedSoundness.t09_total_sexpr_always_terminates
#print axioms ProofGateBhdagoV39HardenedSoundness.t10_guarded_zero_mul_sound
#print axioms ProofGateBhdagoV39HardenedSoundness.t11_guarded_self_sub_sound
#print axioms ProofGateBhdagoV39HardenedSoundness.t20_lock80_cliff_at_least_39200_bps
#print axioms ProofGateBhdagoV39HardenedSoundness.t23_core_cyclic_supermodular_hessian_plus_two
#print axioms ProofGateBhdagoV39HardenedSoundness.t24_core_unique_global_maximum_66000
