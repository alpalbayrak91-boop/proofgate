/-!
SPDX-FileCopyrightText: 2026 AlpLab Research
SPDX-License-Identifier: MIT

ProofGate PG-35 B1 (v2.1) Alpha-Normalization Soundness (Pure-Init Lean 4.36.0)
================================================================================

NEYI KANITLAR (Evrensel `forall` teoremler, sonlu nokta sinamasi / `decide` degil):
  1. `substExpr_preserves_proj_mem`: Nitelikli sonekler (`Tok.proj f`, orn. `Nat.zero` icindeki `.zero`)
     herhangi bir eszamanli baglayici eslemesi `sigma` altinda kesinlikle degismez.
  2. `normForall_idempotent` & `normForall_ascii_unicode_eq`: ASCII `forall` ve Unicode `∀`
     belirteclerini tek kanonik niceleyiciye ceviren donusum her ifade listesi icin esguctur
     (idempotent) ve iki bicimi birbirine esitler.
  3. `freshId_not_mem` & `freshId_injective`: Serbest degiskenler listesinin ust sinirindan
     secilen taze alfa kimlikleri (`maxNat free + 1 + idx`) hicbir serbest kimlikle cakisamaz
     ve farkli baglayici indisleri icin birebirdir.
  4. `substTok_no_free_capture`: Serbest-ayrik eszamanli esleme altinda bagli bir degisken
     asla serbest bir degiskenle (orn. `__alpha_0`) cakisamaz.
  5. `substTok_no_sequential_capture`: Birebir eszamanli esleme farkli iki bagli degiskeni
     (orn. `x_long` ve `_b0`) asla ayni cikti belirtecine cokertemez.
  6. `substExpr_injective` & `pg35_b1_tautology_attack_blocked`: Birebir ve serbest-ayrik
     eszamanli esleme tum ifade listeleri uzerinde birebirdir; dolayisiyla `x = free_y` ile
     `x = x` asla ayni kanonik ifadeye donusmez.

NEYI KANITLAMAZ (Acik sinirlar):
  - Python `re` kutuphanesinin C-duzeyi regex motoru Lean icine gomulmemistir; kanit soyut
    belirtec dizisi (`List Tok`) modeli uzerindedir.
  - Tam Lean 4 ic ice `let`/`match` kapsam golgelemesi veya makro acilimi modellenmemistir.
-/

namespace ProofGate.PG35.B1

/-- Abstract token stream produced by PG35-B1 lexer:
    - `ident id`: standalone identifier (not preceded by `.`), e.g. `x`, `x'`, `zero` in `zero.succ`
    - `proj fieldId`: dot-qualified suffix (preceded by `.`), e.g. `.zero` in `Nat.zero`
    - `kwForall`: ASCII `forall` keyword
    - `uniForall`: Unicode `∀` quantifier
    - `sym code`: punctuation/operator token -/
inductive Tok where
  | ident (id : Nat)
  | proj (fieldId : Nat)
  | kwForall
  | uniForall
  | sym (code : Nat)
  deriving DecidableEq, Repr

/-- PG35-B1b: Canonicalize ASCII `forall` and Unicode `∀` to a single quantifier token (`uniForall`). -/
def normForallTok : Tok -> Tok
  | .kwForall => .uniForall
  | t => t

def normForall (ts : List Tok) : List Tok :=
  ts.map normForallTok

theorem normForallTok_idempotent (t : Tok) :
    normForallTok (normForallTok t) = normForallTok t := by
  cases t <;> rfl

theorem normForall_idempotent (ts : List Tok) :
    normForall (normForall ts) = normForall ts := by
  induction ts with
  | nil => rfl
  | cons t rest _ =>
    simp [normForall, normForallTok_idempotent]

theorem normForall_ascii_unicode_eq (pre suf : List Tok) :
    normForall (pre ++ [.kwForall] ++ suf) = normForall (pre ++ [.uniForall] ++ suf) := by
  simp [normForall, List.map_append, normForallTok]

/-- PG35-B1a: Simultaneous single-pass token substitution.
    Only standalone `Tok.ident` is rewritten; dot-qualified `Tok.proj` is strictly invariant. -/
def substTok (sigma : Nat -> Option Nat) : Tok -> Tok
  | .ident n =>
    match sigma n with
    | some m => .ident m
    | none => .ident n
  | t => t

def substExpr (sigma : Nat -> Option Nat) (ts : List Tok) : List Tok :=
  ts.map (substTok sigma)

theorem substTok_preserves_proj (sigma : Nat -> Option Nat) (f : Nat) :
    substTok sigma (.proj f) = .proj f := rfl

theorem substExpr_preserves_proj_mem (sigma : Nat -> Option Nat) (ts : List Tok) (f : Nat)
    (h : Tok.proj f ∈ ts) : Tok.proj f ∈ substExpr sigma ts := by
  induction ts with
  | nil => cases h
  | cons t rest ih =>
    simp only [List.mem_cons] at h
    simp only [substExpr, List.map_cons, List.mem_cons]
    cases h with
    | inl heq =>
      subst heq
      exact Or.inl rfl
    | inr hmem =>
      exact Or.inr (ih hmem)

/-- PG35-B1d: Maximum identifier in a list of free variable IDs. -/
def maxNat : List Nat -> Nat
  | [] => 0
  | x :: xs => max x (maxNat xs)

theorem le_maxNat_of_mem {xs : List Nat} {x : Nat} (h : x ∈ xs) : x ≤ maxNat xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    simp only [List.mem_cons] at h
    simp only [maxNat]
    cases h with
    | inl heq =>
      subst heq
      exact Nat.le_max_left x (maxNat ys)
    | inr hmem =>
      exact Nat.le_trans (ih hmem) (Nat.le_max_right y (maxNat ys))

/-- Fresh alpha ID generator guaranteed disjoint from all free identifiers. -/
def freshId (freeIds : List Nat) (idx : Nat) : Nat :=
  maxNat freeIds + 1 + idx

theorem freshId_gt_of_mem (freeIds : List Nat) (idx : Nat) {v : Nat} (h : v ∈ freeIds) :
    v < freshId freeIds idx := by
  have hle : v ≤ maxNat freeIds := le_maxNat_of_mem h
  unfold freshId
  omega

theorem freshId_not_mem (freeIds : List Nat) (idx : Nat) :
    freshId freeIds idx ∉ freeIds := by
  intro hmem
  have hlt := freshId_gt_of_mem freeIds idx hmem
  omega

theorem freshId_injective (freeIds : List Nat) (i j : Nat)
    (h : freshId freeIds i = freshId freeIds j) : i = j := by
  unfold freshId at h
  omega

/-- Well-formed PG35-B1 simultaneous binder map:
    1. Injective on bound domain (`h_inj`).
    2. Image of bound variables is disjoint from all unmapped (free) identifiers (`h_disjoint`). -/
structure SafeBinderMap (sigma : Nat -> Option Nat) : Prop where
  h_inj : ∀ a b m, sigma a = some m -> sigma b = some m -> a = b
  h_disjoint : ∀ a m v, sigma a = some m -> sigma v = none -> m ≠ v

theorem substTok_no_free_capture {sigma : Nat -> Option Nat} (hs : SafeBinderMap sigma)
    (b v : Nat) {m : Nat} (hb : sigma b = some m) (hv : sigma v = none) :
    substTok sigma (.ident b) ≠ substTok sigma (.ident v) := by
  simp [substTok, hb, hv]
  exact hs.h_disjoint b m v hb hv

theorem substTok_no_sequential_capture {sigma : Nat -> Option Nat} (hs : SafeBinderMap sigma)
    (b1 b2 m1 m2 : Nat) (h1 : sigma b1 = some m1) (h2 : sigma b2 = some m2) (hne : b1 ≠ b2) :
    substTok sigma (.ident b1) ≠ substTok sigma (.ident b2) := by
  simp [substTok, h1, h2]
  intro heq
  subst heq
  exact hne (hs.h_inj b1 b2 m1 h1 h2)

theorem substTok_injective {sigma : Nat -> Option Nat} (hs : SafeBinderMap sigma)
    (t1 t2 : Tok) (h : substTok sigma t1 = substTok sigma t2) : t1 = t2 := by
  cases t1 <;> cases t2 <;> simp [substTok] at h
  all_goals try (split at h <;> cases h)
  case ident.ident a b =>
    cases ha : sigma a with
    | none =>
      cases hb : sigma b with
      | none =>
        simp [ha, hb] at h
        exact congrArg Tok.ident h
      | some mb =>
        simp [ha, hb] at h
        exact False.elim ((hs.h_disjoint b mb a hb ha) h.symm)
    | some ma =>
      cases hb : sigma b with
      | none =>
        simp [ha, hb] at h
        exact False.elim ((hs.h_disjoint a ma b ha hb) h)
      | some mb =>
        simp [ha, hb] at h
        subst h
        exact congrArg Tok.ident (hs.h_inj a b ma ha hb)
  case proj.proj f1 f2 => exact congrArg Tok.proj h
  case kwForall.kwForall => rfl
  case uniForall.uniForall => rfl
  case sym.sym c1 c2 => exact congrArg Tok.sym h

theorem substExpr_injective {sigma : Nat -> Option Nat} (hs : SafeBinderMap sigma)
    (ts1 ts2 : List Tok) (h : substExpr sigma ts1 = substExpr sigma ts2) : ts1 = ts2 := by
  induction ts1 generalizing ts2 with
  | nil =>
    cases ts2 with
    | nil => rfl
    | cons _ _ => simp [substExpr] at h
  | cons x xs ih =>
    cases ts2 with
    | nil => simp [substExpr] at h
    | cons y ys =>
      simp [substExpr] at h
      have hxy : x = y := substTok_injective hs x y h.1
      have hxs : xs = ys := ih ys h.2
      rw [hxy, hxs]

/-- Direct corollary: a tautology weakening attack `(x = free_y) ~> (x = x)` can never
    produce the same canonical token stream under any `SafeBinderMap`. -/
theorem pg35_b1_tautology_attack_blocked {sigma : Nat -> Option Nat} (hs : SafeBinderMap sigma)
    (eqSym x freeY : Nat) (hne : x ≠ freeY) :
    substExpr sigma [.ident x, .sym eqSym, .ident freeY]
      ≠ substExpr sigma [.ident x, .sym eqSym, .ident x] := by
  intro heq
  have htoks := substExpr_injective hs _ _ heq
  injection htoks with _ htail
  injection htail with _ hlast
  injection hlast with hinner
  injection hinner with hxf
  exact hne hxf.symm

#print axioms normForall_idempotent
#print axioms normForall_ascii_unicode_eq
#print axioms substExpr_preserves_proj_mem
#print axioms freshId_not_mem
#print axioms freshId_injective
#print axioms substTok_no_free_capture
#print axioms substTok_no_sequential_capture
#print axioms substTok_injective
#print axioms substExpr_injective
#print axioms pg35_b1_tautology_attack_blocked

end ProofGate.PG35.B1
