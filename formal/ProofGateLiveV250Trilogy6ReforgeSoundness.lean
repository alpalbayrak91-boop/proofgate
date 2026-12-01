-- SPDX-License-Identifier: MIT
/-!
# ProofGate-Live v2.5.0: Trilogy-6 + REFORGE + POMA + CrossCheck + BinderHash Formal Soundness

Package   : SAAT-fsporkulubu9-202611300035
Work Item : IS-K4-PGLIVE-V250-TRILOGY6-REFORGE-ROUTER-20261130
Topic     : KONU-4-ONCU-ARGE-VITRIN
Compiler  : Pure-Init Lean 4.36.0 (`--trust=0 -DwarningAsError=true`), 0 sorryAx
Compliance: KURAL-3 (zero ASCII-36 bytes, currency in USD only)
-/

namespace ProofGateLiveV250

/-! ## Section 1: REFORGE 5-Axis Conjunctive Repair Gate (`PGLIVE-V25-D2`, `arXiv:2611.33748v1`) -/

def reforgeAccept (syntaxClean triggerFixed offTriggerPreserved securityClean costBounded : Bool) : Bool :=
  syntaxClean && triggerFixed && offTriggerPreserved && securityClean && costBounded

def countTestbenchOnly : List (Bool × Bool) -> Nat
  | [] => 0
  | (trig, _) :: rest => (if trig then 1 else 0) + countTestbenchOnly rest

def countChecked : List (Bool × Bool) -> Nat
  | [] => 0
  | (trig, offAndSec) :: rest => (if trig && offAndSec then 1 else 0) + countChecked rest

theorem reforge_empty_rejected :
    reforgeAccept false false false false false = false := rfl

theorem reforge_offtrigger_evasion_rejected :
    reforgeAccept true true false true true = false := rfl

theorem reforge_accept_iff_all_five (s t o sec c : Bool) :
    reforgeAccept s t o sec c = true ↔
      (s = true ∧ t = true ∧ o = true ∧ sec = true ∧ c = true) := by
  cases s <;> cases t <;> cases o <;> cases sec <;> cases c <;> decide

theorem reforge_checked_le_testbench_only (runs : List (Bool × Bool)) :
    countChecked runs <= countTestbenchOnly runs := by
  induction runs with
  | nil => exact Nat.le_refl 0
  | cons hd tl ih =>
    rcases hd with ⟨trig, offAndSec⟩
    cases trig <;> cases offAndSec <;> simp [countChecked, countTestbenchOnly] <;> omega

def cirfixFiveRunSample : List (Bool × Bool) :=
  [(true, true), (true, false), (true, false), (true, false), (false, true)]

theorem reforge_cirfix_inflation_witness :
    countTestbenchOnly cirfixFiveRunSample = 4 ∧
    countChecked cirfixFiveRunSample = 1 ∧
    3 * countChecked cirfixFiveRunSample < countTestbenchOnly cirfixFiveRunSample := by
  decide

/-! ## Section 2: POMA Process-Chain Transition Survival (`arXiv:2611.30590v1`) -/

def pomaChainValid : List Bool -> Bool
  | [] => false
  | [s] => s
  | s :: rest => s && pomaChainValid rest

def finalFlagOnly : List Bool -> Bool
  | [] => false
  | [s] => s
  | _ :: rest => finalFlagOnly rest

theorem poma_chain_cons_sound (s : Bool) (rest : List Bool) (hne : rest ≠ []) :
    pomaChainValid (s :: rest) = true -> s = true ∧ pomaChainValid rest = true := by
  cases rest with
  | nil => intro _; contradiction
  | cons b tl =>
    cases s <;> simp [pomaChainValid]

theorem poma_midchain_attrition_rejects :
    pomaChainValid [true, false, true, true] = false := rfl

theorem poma_final_flag_spoof_separation :
    finalFlagOnly [true, false, true] = true ∧
    pomaChainValid [true, false, true] = false := by
  decide

/-! ## Section 3: CrossCheck Tropical `(max, +)` & Farkas Ranking (`arXiv:2611.31430v1`) -/

def tropMax (a b : Nat) : Nat :=
  if a <= b then b else a

theorem crosscheck_tropical_branch_sound (b1 b2 env : Nat)
    (h1 : b1 <= env) (h2 : b2 <= env) :
    tropMax b1 b2 <= env := by
  unfold tropMax
  split <;> omega

theorem crosscheck_tropical_seq_compose (a b envA envB : Nat)
    (ha : a <= envA) (hb : b <= envB) :
    a + b <= envA + envB := by
  omega

theorem crosscheck_farkas_strict_decrease (vCurr vNext stepCost : Nat)
    (hpos : 0 < stepCost) (hdec : vNext + stepCost <= vCurr) :
    vNext < vCurr := by
  omega

theorem crosscheck_farkas_loop_bound (steps stepCost vEnd vStart : Nat)
    (hinv : steps * stepCost + vEnd <= vStart) :
    steps * stepCost <= vStart := by
  omega

/-! ## Section 4: Modulo-Currying & Symmetric Binder Canonicalization (`arXiv:2611.29603v1`) -/

inductive TypeExpr where
  | atom : Nat -> TypeExpr
  | prod : TypeExpr -> TypeExpr -> TypeExpr
  | arr  : TypeExpr -> TypeExpr -> TypeExpr
  deriving DecidableEq, Repr

def uncurryArity : TypeExpr -> Nat
  | TypeExpr.atom _ => 1
  | TypeExpr.prod a b => uncurryArity a + uncurryArity b
  | TypeExpr.arr _ _ => 1

def canonBinderPair (a b : Nat) : Nat × Nat :=
  if a <= b then (a, b) else (b, a)

def canonEqPair (lhs rhs : Nat) : Nat × Nat :=
  if lhs <= rhs then (lhs, rhs) else (rhs, lhs)

theorem binder_canon_pair_symm (a b : Nat) :
    canonBinderPair a b = canonBinderPair b a := by
  unfold canonBinderPair
  by_cases hab : a <= b
  · by_cases hba : b <= a
    · have heq : a = b := Nat.le_antisymm hab hba
      subst heq
      simp
    · simp [hab, hba]
  · have hba : b <= a := by omega
    simp [hab, hba]

theorem eq_orient_symm (lhs rhs : Nat) :
    canonEqPair lhs rhs = canonEqPair rhs lhs := by
  unfold canonEqPair
  by_cases hlr : lhs <= rhs
  · by_cases hrl : rhs <= lhs
    · have heq : lhs = rhs := Nat.le_antisymm hlr hrl
      subst heq
      simp
    · simp [hlr, hrl]
  · have hrl : rhs <= lhs := by omega
    simp [hlr, hrl]

theorem uncurry_telescope_arity_assoc (a b c : TypeExpr) :
    uncurryArity (TypeExpr.prod (TypeExpr.prod a b) c) =
    uncurryArity (TypeExpr.prod a (TypeExpr.prod b c)) := by
  simp [uncurryArity, Nat.add_assoc]

/-! ## Section 5: Multi-Pass Hex URI Byte-36 Pre-Gate (`PGLIVE-V25-D4`) -/

def hexNibbleVal (b : Nat) : Option Nat :=
  if 48 <= b && b <= 57 then some (b - 48)
  else if 65 <= b && b <= 70 then some (b - 55)
  else if 97 <= b && b <= 102 then some (b - 87)
  else none

def unquoteOnceBytes : List Nat -> List Nat
  | 37 :: h1 :: h2 :: rest =>
    match hexNibbleVal h1, hexNibbleVal h2 with
    | some v1, some v2 => (16 * v1 + v2) :: unquoteOnceBytes rest
    | _, _ => 37 :: unquoteOnceBytes (h1 :: h2 :: rest)
  | b :: rest => b :: unquoteOnceBytes rest
  | [] => []

def containsByte36 : List Nat -> Bool
  | [] => false
  | b :: rest => decide (b = 36) || containsByte36 rest

def multipassHasByte36 (bs : List Nat) : Bool :=
  let p1 := unquoteOnceBytes bs
  let p2 := unquoteOnceBytes p1
  let p3 := unquoteOnceBytes p2
  containsByte36 bs || containsByte36 p1 || containsByte36 p2 || containsByte36 p3

theorem multipass_uri_chr36_catches_double_encoded :
    containsByte36 (unquoteOnceBytes [37, 50, 53, 50, 52]) = false ∧
    multipassHasByte36 [37, 50, 53, 50, 52] = true := by
  decide

/-! ## Section 6: Pure-AST 6-Ring Cyclic Supermodular Gate (`gate6RingV250`) -/

def tailConcaveTerm (r : Int) : Int :=
  if r > 80 then
    let t := r - 80
    (t * (41 - t)) / 2
  else 0

def gate6RingCore (r0 r1 r2 r3 r4 r5 : Int) : Int :=
  let d0 := r0 - 60
  let d1 := r1 - 60
  let d2 := r2 - 60
  let d3 := r3 - 60
  let d4 := r4 - 60
  let d5 := r5 - 60
  let lin := 200 * (d0 + d1 + d2 + d3 + d4 + d5)
  let cyc := 2 * (d0 * d1 + d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d0)
  let tail := tailConcaveTerm r0 + tailConcaveTerm r1 + tailConcaveTerm r2 +
              tailConcaveTerm r3 + tailConcaveTerm r4 + tailConcaveTerm r5
  6600 + lin + cyc + tail

def inBounds100 (r : Int) : Bool :=
  decide (0 <= r) && decide (r <= 100)

def inRingFloor60 (r : Int) : Bool :=
  decide (60 <= r) && decide (r <= 100)

def gate6RingV250 (r0 r1 r2 r3 r4 r5 : Int) : Int :=
  if !(inBounds100 r0 && inBounds100 r1 && inBounds100 r2 &&
       inBounds100 r3 && inBounds100 r4 && inBounds100 r5) then
    -31000
  else if !(inRingFloor60 r0 && inRingFloor60 r1 && inRingFloor60 r2 &&
            inRingFloor60 r3 && inRingFloor60 r4 && inRingFloor60 r5) then
    -28500
  else
    gate6RingCore r0 r1 r2 r3 r4 r5

theorem gate6RingV250_floor_violation (r0 r1 r2 r3 r4 r5 : Int)
    (hb0 : 0 <= r0 ∧ r0 < 60)
    (hb1 : 0 <= r1 ∧ r1 <= 100)
    (hb2 : 0 <= r2 ∧ r2 <= 100)
    (hb3 : 0 <= r3 ∧ r3 <= 100)
    (hb4 : 0 <= r4 ∧ r4 <= 100)
    (hb5 : 0 <= r5 ∧ r5 <= 100) :
    gate6RingV250 r0 r1 r2 r3 r4 r5 = -28500 := by
  unfold gate6RingV250 inBounds100 inRingFloor60
  have h0a : decide (0 <= r0) = true := decide_eq_true hb0.1
  have h0b : decide (r0 <= 100) = true := decide_eq_true (by omega)
  have h1a : decide (0 <= r1) = true := decide_eq_true hb1.1
  have h1b : decide (r1 <= 100) = true := decide_eq_true hb1.2
  have h2a : decide (0 <= r2) = true := decide_eq_true hb2.1
  have h2b : decide (r2 <= 100) = true := decide_eq_true hb2.2
  have h3a : decide (0 <= r3) = true := decide_eq_true hb3.1
  have h3b : decide (r3 <= 100) = true := decide_eq_true hb3.2
  have h4a : decide (0 <= r4) = true := decide_eq_true hb4.1
  have h4b : decide (r4 <= 100) = true := decide_eq_true hb4.2
  have h5a : decide (0 <= r5) = true := decide_eq_true hb5.1
  have h5b : decide (r5 <= 100) = true := decide_eq_true hb5.2
  have hf0 : decide (60 <= r0) = false := decide_eq_false (by omega)
  simp [h0a, h0b, h1a, h1b, h2a, h2b, h3a, h3b, h4a, h4b, h5a, h5b, hf0]

theorem gate6RingV250_cliff_at_60 :
    gate6RingV250 60 60 60 60 60 60 = 6600 ∧
    gate6RingV250 59 60 60 60 60 60 = -28500 ∧
    gate6RingV250 60 60 60 60 60 60 - gate6RingV250 59 60 60 60 60 60 = 35100 := by
  decide

theorem gate6RingV250_lock80_and_max100 :
    gate6RingV250 80 80 80 80 80 80 = 35400 ∧
    gate6RingV250 100 100 100 100 100 100 = 75060 := by
  decide

theorem gate6RingCore_cyclic_supermodular_hessian (r0 r1 r2 r3 r4 r5 : Int) :
    gate6RingCore (r0 + 1) (r1 + 1) r2 r3 r4 r5 -
    gate6RingCore (r0 + 1) r1 r2 r3 r4 r5 -
    gate6RingCore r0 (r1 + 1) r2 r3 r4 r5 +
    gate6RingCore r0 r1 r2 r3 r4 r5 = 2 := by
  unfold gate6RingCore
  have hring : ∀ (a0 a1 d2 d3 d4 d5 t0a t0b t1a t1b tr : Int),
    (6600 + 200 * ((a0 + 1) + (a1 + 1) + d2 + d3 + d4 + d5) +
      2 * ((a0 + 1) * (a1 + 1) + (a1 + 1) * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * (a0 + 1)) +
      (t0b + t1b + tr)) -
    (6600 + 200 * ((a0 + 1) + a1 + d2 + d3 + d4 + d5) +
      2 * ((a0 + 1) * a1 + a1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * (a0 + 1)) +
      (t0b + t1a + tr)) -
    (6600 + 200 * (a0 + (a1 + 1) + d2 + d3 + d4 + d5) +
      2 * (a0 * (a1 + 1) + (a1 + 1) * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * a0) +
      (t0a + t1b + tr)) +
    (6600 + 200 * (a0 + a1 + d2 + d3 + d4 + d5) +
      2 * (a0 * a1 + a1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * a0) +
      (t0a + t1a + tr)) = 2 := by
    intro a0 a1 d2 d3 d4 d5 t0a t0b t1a t1b tr
    have hmul1 : (a0 + 1) * (a1 + 1) = a0 * a1 + a0 + a1 + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      omega
    have hmul2 : (a0 + 1) * a1 = a0 * a1 + a1 := by
      rw [Int.add_mul]
      omega
    have hmul3 : a0 * (a1 + 1) = a0 * a1 + a0 := by
      rw [Int.mul_add]
      omega
    have hmul4 : (a1 + 1) * d2 = a1 * d2 + d2 := by
      rw [Int.add_mul]
      omega
    have hmul5 : d5 * (a0 + 1) = d5 * a0 + d5 := by
      rw [Int.mul_add]
      omega
    rw [hmul1, hmul2, hmul3, hmul4, hmul5]
    omega
  have hr0 : r0 + 1 - 60 = (r0 - 60) + 1 := by omega
  have hr1 : r1 + 1 - 60 = (r1 - 60) + 1 := by omega
  dsimp only []
  rw [hr0, hr1]
  have hexact := hring (r0 - 60) (r1 - 60) (r2 - 60) (r3 - 60) (r4 - 60) (r5 - 60)
    (tailConcaveTerm r0) (tailConcaveTerm (r0 + 1))
    (tailConcaveTerm r1) (tailConcaveTerm (r1 + 1))
    (tailConcaveTerm r2 + tailConcaveTerm r3 + tailConcaveTerm r4 + tailConcaveTerm r5)
  omega

#print axioms reforge_empty_rejected
#print axioms reforge_offtrigger_evasion_rejected
#print axioms reforge_accept_iff_all_five
#print axioms reforge_checked_le_testbench_only
#print axioms reforge_cirfix_inflation_witness
#print axioms poma_chain_cons_sound
#print axioms poma_midchain_attrition_rejects
#print axioms poma_final_flag_spoof_separation
#print axioms crosscheck_tropical_branch_sound
#print axioms crosscheck_tropical_seq_compose
#print axioms crosscheck_farkas_strict_decrease
#print axioms crosscheck_farkas_loop_bound
#print axioms binder_canon_pair_symm
#print axioms eq_orient_symm
#print axioms uncurry_telescope_arity_assoc
#print axioms multipass_uri_chr36_catches_double_encoded
#print axioms gate6RingV250_floor_violation
#print axioms gate6RingV250_cliff_at_60
#print axioms gate6RingV250_lock80_and_max100
#print axioms gate6RingCore_cyclic_supermodular_hessian

end ProofGateLiveV250
