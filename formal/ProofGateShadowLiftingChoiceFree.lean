-- SPDX-License-Identifier: MIT
/-!
ProofGateShadowLiftingChoiceFree.lean
Pure-Init Lean 4 Formalization (0 Mathlib, 0 Classical.choice, 0 Quot.sound, 0 decide, 0 omega, 0 sorry)
Package: KOMUTAN-DALGA-20261222-00-mahmutmaho31 | Topic: KONU-1-BULUT-OS / KONU-3 | Seat: mahmutmaho3169 (Carbon)

Verifies C1..C5 Shadow-Lifting theorems and bounded divergence checker soundness/completeness
from OM-DEGER-chat-d7262b6edf (Ultramath #56) using purely structural equality (`natEq`, `intEq`).
-/

namespace ProofGateShadowLifting

def natEq : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => natEq a b

def natLeB : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natLeB a b

theorem natEq_refl : ∀ (a : Nat), natEq a a = true
  | 0 => rfl
  | a + 1 => natEq_refl a

theorem natEq_eq : ∀ {a b : Nat}, natEq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => congrArg Nat.succ (natEq_eq h)

theorem natLeB_of_le : ∀ (a b : Nat), a ≤ b → natLeB a b = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | a + 1, b + 1, h => natLeB_of_le a b (Nat.le_of_succ_le_succ h)

def intEq : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b => natEq a b
  | Int.negSucc a, Int.negSucc b => natEq a b
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc _, Int.ofNat _ => false

theorem intEq_refl : ∀ (x : Int), intEq x x = true
  | Int.ofNat a => natEq_refl a
  | Int.negSucc a => natEq_refl a

theorem intEq_eq : ∀ {x y : Int}, intEq x y = true → x = y
  | Int.ofNat _, Int.ofNat _, h => congrArg Int.ofNat (natEq_eq h)
  | Int.negSucc _, Int.negSucc _, h => congrArg Int.negSucc (natEq_eq h)
  | Int.ofNat _, Int.negSucc _, h => Bool.noConfusion h
  | Int.negSucc _, Int.ofNat _, h => Bool.noConfusion h

/-! ## Section 0: Bounded Finite Shadow-Lifting Checker (Soundness & Completeness) -/

def findDivergence : Nat → (Nat → Int) → (Nat → Int) → Option Nat
  | 0, _, _ => none
  | B + 1, leanF, exactF =>
      match findDivergence B leanF exactF with
      | some w => some w
      | none =>
          match intEq (leanF B) (exactF B) with
          | true => none
          | false => some B

theorem findDivergence_sound :
    ∀ (B : Nat) (leanF exactF : Nat → Int) (w : Nat),
      findDivergence B leanF exactF = some w →
      w < B ∧ leanF w ≠ exactF w
  | 0, _, _, _, h => nomatch h
  | B + 1, leanF, exactF, w, h => by
      unfold findDivergence at h
      cases hprev : findDivergence B leanF exactF with
      | some w0 =>
          rw [hprev] at h
          have heq : w0 = w := Option.some.inj h
          subst heq
          have ih := findDivergence_sound B leanF exactF w0 hprev
          exact And.intro (Nat.lt_trans ih.1 (Nat.lt_succ_self B)) ih.2
      | none =>
          rw [hprev] at h
          cases hcmp : intEq (leanF B) (exactF B) with
          | true =>
              rw [hcmp] at h
              exact nomatch h
          | false =>
              rw [hcmp] at h
              have heq : B = w := Option.some.inj h
              subst heq
              refine And.intro (Nat.lt_succ_self B) ?_
              intro heqVal
              have htrue : intEq (leanF B) (exactF B) = true :=
                heqVal ▸ intEq_refl (leanF B)
              exact Bool.noConfusion (Eq.trans hcmp.symm htrue)

theorem findDivergence_complete :
    ∀ (B : Nat) (leanF exactF : Nat → Int),
      findDivergence B leanF exactF = none →
      ∀ n, n < B → leanF n = exactF n
  | 0, _, _, _, _, hn => False.elim (Nat.not_lt_zero _ hn)
  | B + 1, leanF, exactF, h, n, hn => by
      unfold findDivergence at h
      cases hprev : findDivergence B leanF exactF with
      | some w0 =>
          rw [hprev] at h
          exact nomatch h
      | none =>
          rw [hprev] at h
          cases hcmp : intEq (leanF B) (exactF B) with
          | false =>
              rw [hcmp] at h
              exact nomatch h
          | true =>
              cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with
              | inl hlt =>
                  exact findDivergence_complete B leanF exactF hprev n hlt
              | inr heq =>
                  subst heq
                  exact intEq_eq hcmp

/-! ## Section 1: C1 (`Nat.sub` Truncation & Chained Subtraction) -/

theorem c1_nat_sub_minimal_witness :
    Int.ofNat (0 - 1) ≠ Int.ofNat 0 - Int.ofNat 1 := by
  intro h
  exact nomatch h

theorem c1_nat_sub_guard_preserves (a b : Nat) (h : b ≤ a) :
    Int.ofNat (a - b) = Int.ofNat a - Int.ofNat b :=
  Int.ofNat_sub h

theorem c1_chained_sub_weak_guard_counterexample :
    (2 ≤ 2) ∧ Int.ofNat ((2 - 2) - 1) ≠ (Int.ofNat 2 - Int.ofNat 2) - Int.ofNat 1 := by
  refine And.intro (Nat.le_refl 2) ?_
  intro h
  exact nomatch h

theorem c1_chained_sub_strong_guard_preserves (a b c : Nat) (h : b + c ≤ a) :
    Int.ofNat ((a - b) - c) = (Int.ofNat a - Int.ofNat b) - Int.ofNat c := by
  have hb : b ≤ a := Nat.le_trans (Nat.le_add_right b c) h
  have hc : c ≤ a - b := by
    have hsum : c + b ≤ a := Nat.add_comm c b ▸ h
    exact (Nat.le_sub_iff_add_le hb).mpr hsum
  have h1 : Int.ofNat ((a - b) - c) = Int.ofNat (a - b) - Int.ofNat c := Int.ofNat_sub hc
  have h2 : Int.ofNat (a - b) - Int.ofNat c = (Int.ofNat a - Int.ofNat b) - Int.ofNat c :=
    congrArg (fun z => z - Int.ofNat c) (Int.ofNat_sub hb)
  exact Eq.trans h1 h2

/-! ## Section 2: C2 (`Nat.div` Floor Truncation & Harmonic Partial Sums) -/

theorem c2_div_minimal_witness : (1 / 2) * 2 ≠ 1 := by
  intro h
  exact nomatch h

theorem c2_div_guard_preserves (a b : Nat) (_hb : 0 < b) (hd : b ∣ a) :
    (a / b) * b = a :=
  Nat.div_mul_cancel hd

theorem c2_harmonic_n2_nat_eq_one : 1 / 1 + 1 / 2 = 1 := rfl

theorem c2_harmonic_n4_nat_eq_one : 1 / 1 + 1 / 2 + 1 / 3 + 1 / 4 = 1 := rfl

/-! ## Section 3: C3 (`IccList` Empty Domain) -/

def IccListFrom (a : Nat) : Nat → List Nat
  | 0 => []
  | len + 1 => a :: IccListFrom (a + 1) len

def IccList (a b : Nat) : List Nat :=
  cond (natLeB a b) (IccListFrom a (b - a + 1)) []

theorem c3_icc_empty_witness : IccList 1 0 = [] := rfl

theorem c3_icc_nonempty_guard (a b : Nat) (h : a ≤ b) :
    a ∈ IccList a b := by
  unfold IccList
  have hle : natLeB a b = true := natLeB_of_le a b h
  have hhead : a ∈ cond true (IccListFrom a (b - a + 1)) [] := by
    have hlen : b - a + 1 = Nat.succ (b - a) := rfl
    exact List.Mem.head (IccListFrom (a + 1) (b - a))
  exact @Eq.ndrec Bool true
    (fun v => a ∈ cond v (IccListFrom a (b - a + 1)) [])
    hhead (natLeB a b) hle.symm

/-! ## Section 4: C4 (`SimpleGraph` Disconnected Vertex Lower Bound) -/

theorem c4_disconnected_min_vertices (d c1 c2 : Nat)
    (h1 : d + 1 ≤ c1) (h2 : d + 1 ≤ c2) :
    2 * (d + 1) ≤ c1 + c2 := by
  have hadd : (d + 1) + (d + 1) ≤ c1 + c2 := Nat.add_le_add h1 h2
  have hmul : 2 * (d + 1) = (d + 1) + (d + 1) := Nat.two_mul (d + 1)
  exact hmul.symm ▸ hadd

def adjK2K1 (u v : Fin 3) : Bool :=
  (natEq u.val 0 && natEq v.val 1) || (natEq u.val 1 && natEq v.val 0)

theorem c4_k2_disjoint_k1_witness :
    adjK2K1 ⟨0, Nat.zero_lt_succ 2⟩ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ = true ∧
    adjK2K1 ⟨0, Nat.zero_lt_succ 2⟩ ⟨2, Nat.lt_succ_self 2⟩ = false ∧
    adjK2K1 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ ⟨2, Nat.lt_succ_self 2⟩ = false :=
  And.intro rfl (And.intro rfl rfl)

/-! ## Section 5: C5 (Finite Equivalence vs Infinite Separation) -/

private theorem nat_mul_le_mul_right_local {a b : Nat} (c : Nat) (h : a ≤ b) :
    a * c ≤ b * c :=
  Nat.mul_le_mul_right c h

theorem c5_finite_equiv :
    ∀ (B : Nat) (f g : Nat → Nat),
      (∀ n, n < B → ∃ C, f n ≤ C * g n) ↔
      (∃ Cmax, ∀ n, n < B → f n ≤ Cmax * g n)
  | 0, _, _ =>
      Iff.intro
        (fun _ => Exists.intro 0 (fun _ hn => False.elim (Nat.not_lt_zero _ hn)))
        (fun _ _ hn => False.elim (Nat.not_lt_zero _ hn))
  | B + 1, f, g => by
      constructor
      · intro h
        have hprev : ∀ n, n < B → ∃ C, f n ≤ C * g n :=
          fun n hn => h n (Nat.lt_trans hn (Nat.lt_succ_self B))
        have ⟨c0, hc0⟩ := (c5_finite_equiv B f g).mp hprev
        have ⟨cB, hcB⟩ := h B (Nat.lt_succ_self B)
        let cmax := Nat.max c0 cB
        refine Exists.intro cmax ?_
        intro n hn
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with
        | inl hlt =>
            exact Nat.le_trans (hc0 n hlt)
              (nat_mul_le_mul_right_local (g n) (Nat.le_max_left c0 cB))
        | inr heq =>
            subst heq
            exact Nat.le_trans hcB
              (nat_mul_le_mul_right_local (g n) (Nat.le_max_right c0 cB))
      · intro ⟨cmax, hcmax⟩ n hn
        exact Exists.intro cmax (hcmax n hn)

theorem c5_infinite_separation :
    (∀ n : Nat, ∃ C : Nat, n + 1 ≤ C * 1) ∧
    ¬ (∃ C : Nat, ∀ n : Nat, n + 1 ≤ C * 1) := by
  constructor
  · intro n
    refine Exists.intro (n + 1) ?_
    rw [Nat.mul_one]
    exact Nat.le_refl (n + 1)
  · intro ⟨C, hC⟩
    have hbad : C + 1 ≤ C * 1 := hC C
    rw [Nat.mul_one] at hbad
    exact Nat.not_succ_le_self C hbad

#print axioms findDivergence_sound
#print axioms findDivergence_complete
#print axioms c1_nat_sub_minimal_witness
#print axioms c1_nat_sub_guard_preserves
#print axioms c1_chained_sub_weak_guard_counterexample
#print axioms c1_chained_sub_strong_guard_preserves
#print axioms c2_div_minimal_witness
#print axioms c2_div_guard_preserves
#print axioms c2_harmonic_n2_nat_eq_one
#print axioms c2_harmonic_n4_nat_eq_one
#print axioms c3_icc_empty_witness
#print axioms c3_icc_nonempty_guard
#print axioms c4_disconnected_min_vertices
#print axioms c4_k2_disjoint_k1_witness
#print axioms c5_finite_equiv
#print axioms c5_infinite_separation

end ProofGateShadowLifting
