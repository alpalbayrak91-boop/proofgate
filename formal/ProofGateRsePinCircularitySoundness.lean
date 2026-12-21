-- SPDX-License-Identifier: MIT
/-
ProofGate RSE Pre-Edit Invariant Pinning & Non-Circular Mutation Gate Soundness.
Pure-Init Lean 4 (zero external imports, zero axioms, --trust=0 -DwarningAsError=true).

Scope boundary:
  1. Universal theorems (tolLe_refl, tolWidened_irrefl, tol_gate_accepts_iff_tolLe,
     tol_gate_accepts_iff_not_widened, tolLe_trans_pos, places_gate_sound,
     nonCircularPass_iff, surviving_mutant_blocks_gate, zero_killed_blocks_gate,
     killed_le_total) hold for ALL natural numbers (arbitrary rational numerators
     and denominators, decimal precision places, and mutant counts) with zero axioms.
  2. Concrete witnesses at the bottom verify exact rational tolerance comparisons
     via kernel reduction (rfl).
-/
set_option autoImplicit false
set_option warningAsError true

namespace ProofGateRsePinCircularity

theorem nat_not_lt_of_le : {a b : Nat} → a ≤ b → ¬ (b < a)
  | 0, _, _, hlt => by cases hlt
  | Nat.succ _, 0, hle, _ => by cases hle
  | Nat.succ _, Nat.succ _, hle, hlt =>
    nat_not_lt_of_le (Nat.le_of_succ_le_succ hle) (Nat.lt_of_succ_lt_succ hlt)

theorem nat_le_of_not_lt : (a b : Nat) → ¬ (b < a) → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | Nat.succ a, 0, hnot => False.elim (hnot (Nat.zero_lt_succ a))
  | Nat.succ a, Nat.succ b, hnot =>
    Nat.succ_le_succ (nat_le_of_not_lt a b (fun h => hnot (Nat.succ_lt_succ h)))

theorem nat_add_le_add_right : {a b : Nat} → a ≤ b → (c : Nat) → a + c ≤ b + c
  | _, _, h, 0 => h
  | _, _, h, Nat.succ c => Nat.succ_le_succ (nat_add_le_add_right h c)

theorem nat_add_lt_add_right : {a b : Nat} → a < b → (c : Nat) → a + c < b + c
  | _, _, h, 0 => h
  | _, _, h, Nat.succ c => Nat.succ_lt_succ (nat_add_lt_add_right h c)

theorem nat_add_le_add_left : (c : Nat) → {a b : Nat} → a ≤ b → c + a ≤ c + b
  | 0, a, b, h =>
    Eq.subst (motive := fun x => x ≤ 0 + b) (Eq.symm (Nat.zero_add a))
      (Eq.subst (motive := fun y => a ≤ y) (Eq.symm (Nat.zero_add b)) h)
  | Nat.succ c, a, b, h =>
    have h1 : Nat.succ (c + a) ≤ Nat.succ (c + b) :=
      Nat.succ_le_succ (nat_add_le_add_left c h)
    Eq.subst (motive := fun x => x ≤ Nat.succ c + b) (Eq.symm (Nat.succ_add c a))
      (Eq.subst (motive := fun y => Nat.succ (c + a) ≤ y) (Eq.symm (Nat.succ_add c b)) h1)

theorem nat_add_lt_add_of_lt_of_le {a b c d : Nat} (hab : a < b) (hcd : c ≤ d) : a + c < b + d :=
  Nat.lt_of_lt_of_le (nat_add_lt_add_right hab c) (nat_add_le_add_left b hcd)

theorem nat_mul_le_mul_right : {a b : Nat} → a ≤ b → (k : Nat) → a * k ≤ b * k
  | a, b, _, 0 =>
    Eq.subst (motive := fun x => x ≤ b * 0) (Eq.symm (Nat.mul_zero a))
      (Eq.subst (motive := fun y => 0 ≤ y) (Eq.symm (Nat.mul_zero b)) (Nat.le_refl 0))
  | a, b, h, Nat.succ k =>
    have ih : a * k ≤ b * k := nat_mul_le_mul_right h k
    have hsum : a * k + a ≤ b * k + b :=
      Nat.le_trans (nat_add_le_add_right ih a) (nat_add_le_add_left (b * k) h)
    Eq.subst (motive := fun x => x ≤ b * Nat.succ k) (Eq.symm (Nat.mul_succ a k))
      (Eq.subst (motive := fun y => a * k + a ≤ y) (Eq.symm (Nat.mul_succ b k)) hsum)

theorem nat_mul_lt_mul_right_pos : {a b : Nat} → (k : Nat) → 0 < k → a < b → a * k < b * k
  | _, _, 0, hk, _ => by cases hk
  | a, b, 1, _, hab =>
    Eq.subst (motive := fun x => x < b * 1) (Eq.symm (Nat.mul_one a))
      (Eq.subst (motive := fun y => a < y) (Eq.symm (Nat.mul_one b)) hab)
  | a, b, Nat.succ (Nat.succ k), _, hab =>
    have ih : a * Nat.succ k < b * Nat.succ k :=
      nat_mul_lt_mul_right_pos (Nat.succ k) (Nat.zero_lt_succ k) hab
    have hsum : a * Nat.succ k + a < b * Nat.succ k + b :=
      nat_add_lt_add_of_lt_of_le ih (Nat.le_of_lt hab)
    Eq.subst (motive := fun x => x < b * Nat.succ (Nat.succ k))
      (Eq.symm (Nat.mul_succ a (Nat.succ k)))
      (Eq.subst (motive := fun y => a * Nat.succ k + a < y)
        (Eq.symm (Nat.mul_succ b (Nat.succ k))) hsum)

theorem nat_le_of_mul_le_mul_right_pos {a b k : Nat} (hk : 0 < k) (h : a * k ≤ b * k) : a ≤ b :=
  nat_le_of_not_lt a b (fun hba => nat_not_lt_of_le h (nat_mul_lt_mul_right_pos k hk hba))

theorem nat_add_comm_pure : (a b : Nat) → a + b = b + a
  | a, 0 => Eq.symm (Nat.zero_add a)
  | a, Nat.succ b =>
    Eq.trans (congrArg Nat.succ (nat_add_comm_pure a b))
      (Eq.symm (Nat.succ_add b a))

theorem nat_add_assoc_pure : (a b c : Nat) → (a + b) + c = a + (b + c)
  | _, _, 0 => rfl
  | a, b, Nat.succ c => congrArg Nat.succ (nat_add_assoc_pure a b c)

theorem nat_succ_mul_pure : (a b : Nat) → Nat.succ a * b = a * b + b
  | _, 0 => rfl
  | a, Nat.succ b =>
    have ih : Nat.succ a * b = a * b + b := nat_succ_mul_pure a b
    have h1 : Nat.succ a * b + Nat.succ a = (a * b + b) + Nat.succ a :=
      congrArg (fun x => x + Nat.succ a) ih
    have h2 : (a * b + b) + Nat.succ a = Nat.succ ((a * b + b) + a) := rfl
    have h3 : (a * b + b) + a = a * b + (b + a) := nat_add_assoc_pure (a * b) b a
    have h4 : a * b + (b + a) = a * b + (a + b) :=
      congrArg (Nat.add (a * b)) (nat_add_comm_pure b a)
    have h5 : a * b + (a + b) = (a * b + a) + b :=
      Eq.symm (nat_add_assoc_pure (a * b) a b)
    Eq.trans h1 (Eq.trans h2 (congrArg Nat.succ (Eq.trans h3 (Eq.trans h4 h5))))

theorem nat_mul_comm_pure : (a b : Nat) → a * b = b * a
  | 0, b => Eq.trans (Nat.zero_mul b) (Eq.symm (Nat.mul_zero b))
  | Nat.succ a, b =>
    Eq.trans (nat_succ_mul_pure a b)
      (congrArg (fun x => x + b) (nat_mul_comm_pure a b))

theorem nat_mul_add_pure : (a b c : Nat) → a * (b + c) = a * b + a * c
  | _, _, 0 => rfl
  | a, b, Nat.succ c =>
    Eq.trans (congrArg (fun x => x + a) (nat_mul_add_pure a b c))
      (nat_add_assoc_pure (a * b) (a * c) a)

theorem nat_mul_assoc_pure : (a b c : Nat) → (a * b) * c = a * (b * c)
  | _, _, 0 => rfl
  | a, b, Nat.succ c =>
    Eq.trans (congrArg (fun x => x + a * b) (nat_mul_assoc_pure a b c))
      (Eq.symm (nat_mul_add_pure a (b * c) b))

def tolLe (n1 d1 n2 d2 : Nat) : Prop :=
  n1 * d2 ≤ n2 * d1

instance instDecidableTolLe (n1 d1 n2 d2 : Nat) : Decidable (tolLe n1 d1 n2 d2) :=
  Nat.decLe (n1 * d2) (n2 * d1)

def tolWidened (nPin dPin nCand dCand : Nat) : Prop :=
  nPin * dCand < nCand * dPin

def tolPinGate (nPin dPin nCand dCand : Nat) : Bool :=
  decide (nCand * dPin ≤ nPin * dCand)

theorem tolLe_refl (n d : Nat) : tolLe n d n d :=
  Nat.le_refl (n * d)

theorem tolWidened_irrefl (n d : Nat) : ¬ tolWidened n d n d :=
  fun h => nat_not_lt_of_le (Nat.le_refl (n * d)) h

theorem tol_gate_accepts_iff_tolLe (nPin dPin nCand dCand : Nat) :
    tolPinGate nPin dPin nCand dCand = true ↔ tolLe nCand dCand nPin dPin :=
  ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩

theorem tol_gate_accepts_iff_not_widened (nPin dPin nCand dCand : Nat) :
    tolPinGate nPin dPin nCand dCand = true ↔ ¬ tolWidened nPin dPin nCand dCand :=
  ⟨fun h => nat_not_lt_of_le (of_decide_eq_true h),
   fun hnot => decide_eq_true (nat_le_of_not_lt (nCand * dPin) (nPin * dCand) hnot)⟩

theorem tolLe_trans_pos {n1 d1 n2 d2 n3 d3 : Nat}
    (hd2 : 0 < d2)
    (h12 : tolLe n1 d1 n2 d2)
    (h23 : tolLe n2 d2 n3 d3) :
    tolLe n1 d1 n3 d3 :=
  have h_left : (n1 * d2) * d3 ≤ (n2 * d1) * d3 := nat_mul_le_mul_right h12 d3
  have h_right : (n2 * d3) * d1 ≤ (n3 * d2) * d1 := nat_mul_le_mul_right h23 d1
  have h_mid_eq : (n2 * d1) * d3 = (n2 * d3) * d1 :=
    Eq.trans (nat_mul_assoc_pure n2 d1 d3)
      (Eq.trans (congrArg (Nat.mul n2) (nat_mul_comm_pure d1 d3))
        (Eq.symm (nat_mul_assoc_pure n2 d3 d1)))
  have h_left' : (n1 * d2) * d3 ≤ (n2 * d3) * d1 :=
    Eq.subst (motive := fun rhs => (n1 * d2) * d3 ≤ rhs) h_mid_eq h_left
  have h_chain : (n1 * d2) * d3 ≤ (n3 * d2) * d1 :=
    Nat.le_trans h_left' h_right
  have h_rearrange_l : (n1 * d2) * d3 = (n1 * d3) * d2 :=
    Eq.trans (nat_mul_assoc_pure n1 d2 d3)
      (Eq.trans (congrArg (Nat.mul n1) (nat_mul_comm_pure d2 d3))
        (Eq.symm (nat_mul_assoc_pure n1 d3 d2)))
  have h_rearrange_r : (n3 * d2) * d1 = (n3 * d1) * d2 :=
    Eq.trans (nat_mul_assoc_pure n3 d2 d1)
      (Eq.trans (congrArg (Nat.mul n3) (nat_mul_comm_pure d2 d1))
        (Eq.symm (nat_mul_assoc_pure n3 d1 d2)))
  have h_chain2 : (n1 * d3) * d2 ≤ (n3 * d2) * d1 :=
    Eq.subst (motive := fun lhs => lhs ≤ (n3 * d2) * d1) h_rearrange_l h_chain
  have h_chain3 : (n1 * d3) * d2 ≤ (n3 * d1) * d2 :=
    Eq.subst (motive := fun rhs => (n1 * d3) * d2 ≤ rhs) h_rearrange_r h_chain2
  nat_le_of_mul_le_mul_right_pos hd2 h_chain3

def placesPinGate (pinnedPlaces candPlaces : Nat) : Bool :=
  decide (pinnedPlaces ≤ candPlaces)

theorem places_gate_sound (pinnedPlaces candPlaces : Nat) :
    placesPinGate pinnedPlaces candPlaces = true ↔ ¬ (candPlaces < pinnedPlaces) :=
  ⟨fun h => nat_not_lt_of_le (of_decide_eq_true h),
   fun hnot => decide_eq_true (nat_le_of_not_lt pinnedPlaces candPlaces hnot)⟩

def nonCircularPass (killed survived : Nat) : Bool :=
  match killed, survived with
  | Nat.succ _, 0 => true
  | 0, _ => false
  | Nat.succ _, Nat.succ _ => false

theorem nonCircularPass_iff (killed survived : Nat) :
    nonCircularPass killed survived = true ↔ (0 < killed ∧ survived = 0) := by
  cases killed with
  | zero =>
    constructor
    · intro h; cases h
    · intro ⟨hlt, _⟩; cases hlt
  | succ k =>
    cases survived with
    | zero =>
      constructor
      · intro _; exact ⟨Nat.zero_lt_succ k, rfl⟩
      · intro _; rfl
    | succ s =>
      constructor
      · intro h; cases h
      · intro ⟨_, hs⟩; cases hs

theorem surviving_mutant_blocks_gate (killed s : Nat) :
    nonCircularPass killed (Nat.succ s) = false :=
  match killed with
  | 0 => rfl
  | Nat.succ _ => rfl

theorem zero_killed_blocks_gate (survived : Nat) :
    nonCircularPass 0 survived = false :=
  rfl

theorem killed_le_total (killed survived : Nat) :
    killed ≤ killed + survived :=
  Nat.le_add_right killed survived

theorem witness_1e10_to_1e2_rejected :
    tolPinGate 1 10000000000 1 100 = false := rfl

theorem witness_1e10_to_1e12_accepted :
    tolPinGate 1 10000000000 1 1000000000000 = true := rfl


/-- B1 Soundness: When `abs_tol` is omitted (`nPin = 0, dPin = 1`), any positive candidate
    slack (`0 < nCand`) is strictly rejected (`tolPinGate 0 1 nCand dCand = false`). -/
theorem b1_implicit_zero_abs_blocks_positive_slack {nCand dCand : Nat}
    (hn : 0 < nCand) :
    tolPinGate 0 1 nCand dCand = false :=
  decide_eq_false (fun hle =>
    have h1 : nCand ≤ 0 * dCand :=
      Eq.subst (motive := fun x => x ≤ 0 * dCand) (Nat.mul_one nCand) hle
    have h2 : nCand ≤ 0 :=
      Eq.subst (motive := fun y => nCand ≤ y) (Nat.zero_mul dCand) h1
    nat_not_lt_of_le h2 hn)

def natEqBool : Nat → Nat → Bool
  | 0, 0 => true
  | Nat.succ a, Nat.succ b => natEqBool a b
  | 0, Nat.succ _ => false
  | Nat.succ _, 0 => false

theorem natEqBool_eq_true_iff : (a b : Nat) → (natEqBool a b = true ↔ a = b)
  | 0, 0 => ⟨fun _ => rfl, fun _ => rfl⟩
  | Nat.succ a, Nat.succ b =>
    ⟨fun h => congrArg Nat.succ ((natEqBool_eq_true_iff a b).mp h),
     fun h => (natEqBool_eq_true_iff a b).mpr (Nat.succ.inj h)⟩
  | 0, Nat.succ _ => ⟨fun h => Bool.noConfusion h, fun h => Nat.noConfusion h⟩
  | Nat.succ _, 0 => ⟨fun h => Bool.noConfusion h, fun h => Nat.noConfusion h⟩

theorem natEqBool_eq_false_of_ne : (a b : Nat) → a ≠ b → natEqBool a b = false
  | 0, 0, hne => False.elim (hne rfl)
  | Nat.succ a, Nat.succ b, hne =>
    natEqBool_eq_false_of_ne a b (fun hab => hne (congrArg Nat.succ hab))
  | 0, Nat.succ _, _ => rfl
  | Nat.succ _, 0, _ => rfl

def kindGuardedTolPinGate (kPin kCand nPin dPin nCand dCand : Nat) : Bool :=
  match natEqBool kPin kCand with
  | true => tolPinGate nPin dPin nCand dCand
  | false => false

/-- B2 Soundness: Kind-guarded pin verification accepts iff kind tag matches AND
    tolerance is not widened. -/
theorem b2_kind_guarded_pin_gate_sound (kPin kCand nPin dPin nCand dCand : Nat) :
    kindGuardedTolPinGate kPin kCand nPin dPin nCand dCand = true ↔
      (kPin = kCand ∧ tolLe nCand dCand nPin dPin) := by
  unfold kindGuardedTolPinGate
  cases hkc : natEqBool kPin kCand with
  | false =>
    constructor
    · intro h; cases h
    · intro ⟨heq, _⟩
      have ht : natEqBool kPin kCand = true := (natEqBool_eq_true_iff kPin kCand).mpr heq
      have hfalse : false = true :=
        Eq.subst (motive := fun b => b = true) hkc ht
      cases hfalse
  | true =>
    constructor
    · intro h
      exact ⟨(natEqBool_eq_true_iff kPin kCand).mp hkc,
             (tol_gate_accepts_iff_tolLe nPin dPin nCand dCand).mp h⟩
    · intro ⟨_, htol⟩
      exact (tol_gate_accepts_iff_tolLe nPin dPin nCand dCand).mpr htol

theorem b2_cross_kind_swap_rejected {kPin kCand : Nat} (hne : kPin ≠ kCand)
    (nPin dPin nCand dCand : Nat) :
    kindGuardedTolPinGate kPin kCand nPin dPin nCand dCand = false :=
  have hfalse : natEqBool kPin kCand = false := natEqBool_eq_false_of_ne kPin kCand hne
  Eq.subst
    (motive := fun b => (match b with | true => tolPinGate nPin dPin nCand dCand | false => false) = false)
    (Eq.symm hfalse)
    rfl

theorem nat_add_pos_not_eq_self : (n extra : Nat) → 0 < extra → n + extra ≠ n
  | _, 0, hextra, _ => by cases hextra
  | 0, Nat.succ e, _, heq =>
    have h0 : Nat.succ e = 0 :=
      Eq.subst (motive := fun x => x = 0) (Nat.zero_add (Nat.succ e)) heq
    Nat.noConfusion h0
  | Nat.succ n, Nat.succ e, hextra, heq =>
    have h1 : Nat.succ (n + Nat.succ e) = Nat.succ n :=
      Eq.subst (motive := fun x => x = Nat.succ n) (Nat.succ_add n (Nat.succ e)) heq
    nat_add_pos_not_eq_self n (Nat.succ e) hextra (Nat.succ.inj h1)

theorem b2_count_equality_blocks_dummy_prefix_injection (nPinned extra : Nat) (hextra : 0 < extra) :
    natEqBool (nPinned + extra) nPinned = false :=
  natEqBool_eq_false_of_ne (nPinned + extra) nPinned (nat_add_pos_not_eq_self nPinned extra hextra)

theorem witness_b1_abs_tol_slack_rejected :
    tolPinGate 0 1 1 100 = false := rfl

end ProofGateRsePinCircularity

#print axioms ProofGateRsePinCircularity.nat_not_lt_of_le
#print axioms ProofGateRsePinCircularity.nat_le_of_not_lt
#print axioms ProofGateRsePinCircularity.nat_add_le_add_right
#print axioms ProofGateRsePinCircularity.nat_add_lt_add_right
#print axioms ProofGateRsePinCircularity.nat_add_le_add_left
#print axioms ProofGateRsePinCircularity.nat_add_lt_add_of_lt_of_le
#print axioms ProofGateRsePinCircularity.nat_mul_le_mul_right
#print axioms ProofGateRsePinCircularity.nat_mul_lt_mul_right_pos
#print axioms ProofGateRsePinCircularity.nat_le_of_mul_le_mul_right_pos
#print axioms ProofGateRsePinCircularity.nat_add_comm_pure
#print axioms ProofGateRsePinCircularity.nat_add_assoc_pure
#print axioms ProofGateRsePinCircularity.nat_succ_mul_pure
#print axioms ProofGateRsePinCircularity.nat_mul_comm_pure
#print axioms ProofGateRsePinCircularity.nat_mul_add_pure
#print axioms ProofGateRsePinCircularity.nat_mul_assoc_pure
#print axioms ProofGateRsePinCircularity.tolLe_refl
#print axioms ProofGateRsePinCircularity.tolWidened_irrefl
#print axioms ProofGateRsePinCircularity.tol_gate_accepts_iff_tolLe
#print axioms ProofGateRsePinCircularity.tol_gate_accepts_iff_not_widened
#print axioms ProofGateRsePinCircularity.tolLe_trans_pos
#print axioms ProofGateRsePinCircularity.places_gate_sound
#print axioms ProofGateRsePinCircularity.nonCircularPass_iff
#print axioms ProofGateRsePinCircularity.surviving_mutant_blocks_gate
#print axioms ProofGateRsePinCircularity.zero_killed_blocks_gate
#print axioms ProofGateRsePinCircularity.killed_le_total
#print axioms ProofGateRsePinCircularity.witness_1e10_to_1e2_rejected
#print axioms ProofGateRsePinCircularity.witness_1e10_to_1e12_accepted
#print axioms ProofGateRsePinCircularity.b1_implicit_zero_abs_blocks_positive_slack
#print axioms ProofGateRsePinCircularity.natEqBool_eq_true_iff
#print axioms ProofGateRsePinCircularity.natEqBool_eq_false_of_ne
#print axioms ProofGateRsePinCircularity.b2_kind_guarded_pin_gate_sound
#print axioms ProofGateRsePinCircularity.b2_cross_kind_swap_rejected
#print axioms ProofGateRsePinCircularity.nat_add_pos_not_eq_self
#print axioms ProofGateRsePinCircularity.b2_count_equality_blocks_dummy_prefix_injection
#print axioms ProofGateRsePinCircularity.witness_b1_abs_tol_slack_rejected
