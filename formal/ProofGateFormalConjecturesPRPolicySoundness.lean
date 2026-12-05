-- SPDX-License-Identifier: MIT
/-!
# FormalConjecturesPRPolicy (Pure-Init Lean 4.36.0)

Tarih: 2026-12-05
Baglam: google-deepmind/formal-conjectures PR #9284 (Erdos210.variants.seven, ~700 satir)
ve PR #9290 (Erdos395.variants.sharp, >300 satir) uzerinde CONTRIBUTING.md#L64-L73 geregi
CHANGES_REQUESTED karari: 50 satirdan uzun ispatlar dis repoda barindirilmali, upstream
dosyada `by sorry` korunmali ve Palomar `formal_proof` baglantisi ile tip denetimi eklenmelidir.

## Neyi Kanitlar?
1. `PolicyInput` uzerindeki `evaluatePolicy` / `policyPass` karar mekanizmasinin bicimsel
   spesifikasyon (`PolicySpec`) ile tam esdeger oldugunu (`policyPass_iff_spec`).
2. 50 satirdan uzun satiri-ici (inline) ispatlarin (`hasSorryStub = false`), eksik Palomar
   `formal_proof` ozniteliginin, eksik tip denetiminin (`hasTypeOfCheck = false`), kisa
   ispatta `sorry` birakilmasinin ve yasakli aksiyom iceriginin (`forbiddenAxiomCount > 0`)
   her zaman reddedildigini (evrensel `forall` teoremlerle, `decide` kullanmadan).
3. Temiz kisa ispatlarin (`proofLines <= 50`) ve eksiksiz harici Palomar kayitlarinin
   (`proofLines > 50`) her zaman kabul edildigini.
4. Harici barindirma modunda (`proofLines > 50`) satir sayisi artsa dahi gecerliligin
   korundugunu (`policyPass_monotone_in_lines_external`).

## Neyi Kanitlamaz?
1. Gercek `.lean` dosyalarini ayristirmaz, diskten satir saymaz veya GitHub PR farklarini
   (diff) okumaz; girdi bayraklarinin (`PolicyInput`) dis denetleyici tarafindan dogru
   cikarildigini varsayar.
2. Palomar baglantisinin ag uzerinde erisilebilir oldugunu veya dis repodaki ispatin
   kendi basina derlendigini dogrulamaz.
3. Erdos 210 veya Erdos 395 problemlerinin matematiksel ispatlarini icermez; yalnizca
   PR politika kapisinin karar mantigini bicimsel olarak dogrular.
-/

namespace FormalConjecturesPRPolicy

/-- Upstream repoda dogrudan inline kabul edilen azami ispat satir sayisi (CONTRIBUTING.md#L64-L73). -/
def maxInlineLines : Nat := 50

/-- Politika kapisina verilen soyut PR metrik ve bayrak girdisi. -/
structure PolicyInput where
  proofLines : Nat
  hasSorryStub : Bool
  hasPalomarFormalProofAttr : Bool
  hasTypeOfCheck : Bool
  forbiddenAxiomCount : Nat
  deriving Repr, DecidableEq

/-- Politika degerlendirme sonucu. -/
inductive Verdict where
  | acceptInline
  | acceptExternal
  | reject
  deriving Repr, DecidableEq

/-- CONTRIBUTING.md#L64-L73 kuralinin calistirilabilir karar fonksiyonu. -/
def evaluatePolicy (inp : PolicyInput) : Verdict :=
  if inp.forbiddenAxiomCount = 0 then
    if inp.proofLines ≤ maxInlineLines then
      if inp.hasSorryStub = false then
        .acceptInline
      else
        .reject
    else
      if inp.hasSorryStub = true ∧ inp.hasPalomarFormalProofAttr = true ∧ inp.hasTypeOfCheck = true then
        .acceptExternal
      else
        .reject
  else
    .reject

/-- Politika kapisindan gecis (Bool) ozeti. -/
def policyPass (inp : PolicyInput) : Bool :=
  match evaluatePolicy inp with
  | .acceptInline => true
  | .acceptExternal => true
  | .reject => false

/-- Politika kapisinin bildirimsel (Prop) spesifikasyonu. -/
def PolicySpec (inp : PolicyInput) : Prop :=
  inp.forbiddenAxiomCount = 0 ∧
    ((inp.proofLines ≤ maxInlineLines ∧ inp.hasSorryStub = false) ∨
     (inp.proofLines > maxInlineLines ∧
       inp.hasSorryStub = true ∧
       inp.hasPalomarFormalProofAttr = true ∧
       inp.hasTypeOfCheck = true))

/-- 1. Tam bicimsel denklik: `policyPass inp = true` ancak ve ancak `PolicySpec inp` saglanir. -/
theorem policyPass_iff_spec (inp : PolicyInput) :
    policyPass inp = true ↔ PolicySpec inp := by
  unfold policyPass evaluatePolicy PolicySpec
  by_cases hAx : inp.forbiddenAxiomCount = 0
  · rw [ite_eq_left hAx]
    by_cases hLen : inp.proofLines ≤ maxInlineLines
    · rw [ite_eq_left hLen]
      by_cases hSorry : inp.hasSorryStub = false
      · rw [ite_eq_left hSorry]
        exact ⟨fun _ => ⟨hAx, Or.inl ⟨hLen, hSorry⟩⟩, fun _ => rfl⟩
      · rw [ite_eq_right hSorry]
        constructor
        · intro h
          cases h
        · intro ⟨_, hDisj⟩
          cases hDisj with
          | inl hIn => exact False.elim (hSorry hIn.2)
          | inr hEx => exact False.elim (Nat.not_lt_of_ge hLen hEx.1)
    · rw [ite_eq_right hLen]
      have hGt : inp.proofLines > maxInlineLines := Nat.lt_of_not_ge hLen
      by_cases hExt : inp.hasSorryStub = true ∧ inp.hasPalomarFormalProofAttr = true ∧ inp.hasTypeOfCheck = true
      · rw [ite_eq_left hExt]
        exact ⟨fun _ => ⟨hAx, Or.inr ⟨hGt, hExt⟩⟩, fun _ => rfl⟩
      · rw [ite_eq_right hExt]
        constructor
        · intro h
          cases h
        · intro ⟨_, hDisj⟩
          cases hDisj with
          | inl hIn => exact False.elim (hLen hIn.1)
          | inr hEx => exact False.elim (hExt hEx.2)
  · rw [ite_eq_right hAx]
    constructor
    · intro h
      cases h
    · intro ⟨hZero, _⟩
      exact False.elim (hAx hZero)

/-- Yardimci: `policyPass inp = false` ancak ve ancak `¬ PolicySpec inp`. -/
theorem policyPass_false_of_not_spec (inp : PolicyInput) (hNot : ¬ PolicySpec inp) :
    policyPass inp = false := by
  cases h : policyPass inp with
  | false => rfl
  | true => exact False.elim (hNot ((policyPass_iff_spec inp).mp h))

/-- 2. 50 satirdan uzun inline ispatlar (`hasSorryStub = false`) reddedilir. -/
theorem policyPass_rejects_long_inline (inp : PolicyInput)
    (hLines : inp.proofLines > 50) (hInline : inp.hasSorryStub = false) :
    policyPass inp = false := by
  apply policyPass_false_of_not_spec
  intro ⟨_, hDisj⟩
  cases hDisj with
  | inl hIn => exact Nat.not_le_of_gt hLines hIn.1
  | inr hEx =>
    have hContra : false = true := Eq.trans (Eq.symm hInline) hEx.2.1
    cases hContra

/-- 3. 50 satirdan uzun ispatta Palomar `formal_proof` ozniteligi eksikse reddedilir. -/
theorem policyPass_rejects_missing_palomar (inp : PolicyInput)
    (hLines : inp.proofLines > 50) (hNoPalomar : inp.hasPalomarFormalProofAttr = false) :
    policyPass inp = false := by
  apply policyPass_false_of_not_spec
  intro ⟨_, hDisj⟩
  cases hDisj with
  | inl hIn => exact Nat.not_le_of_gt hLines hIn.1
  | inr hEx =>
    have hContra : false = true := Eq.trans (Eq.symm hNoPalomar) hEx.2.2.1
    cases hContra

/-- 4. 50 satirdan uzun ispatta tip denetimi (`hasTypeOfCheck`) eksikse reddedilir. -/
theorem policyPass_rejects_missing_typeof (inp : PolicyInput)
    (hLines : inp.proofLines > 50) (hNoTypeOf : inp.hasTypeOfCheck = false) :
    policyPass inp = false := by
  apply policyPass_false_of_not_spec
  intro ⟨_, hDisj⟩
  cases hDisj with
  | inl hIn => exact Nat.not_le_of_gt hLines hIn.1
  | inr hEx =>
    have hContra : false = true := Eq.trans (Eq.symm hNoTypeOf) hEx.2.2.2
    cases hContra

/-- 5. Yasakli aksiyom sayisi sifirdan buyukse her durumda reddedilir. -/
theorem policyPass_rejects_forbidden_axiom (inp : PolicyInput)
    (hAx : inp.forbiddenAxiomCount > 0) :
    policyPass inp = false := by
  apply policyPass_false_of_not_spec
  intro ⟨hZero, _⟩
  rw [hZero] at hAx
  exact Nat.lt_irrefl 0 hAx

/-- 6. 50 satir veya daha kisa, `sorry` icermeyen ve yasakli aksiyomsuz ispat kabul edilir. -/
theorem policyPass_accepts_short_clean (inp : PolicyInput)
    (hLines : inp.proofLines ≤ 50)
    (hNoSorry : inp.hasSorryStub = false)
    (hNoAx : inp.forbiddenAxiomCount = 0) :
    policyPass inp = true := by
  exact (policyPass_iff_spec inp).mpr ⟨hNoAx, Or.inl ⟨hLines, hNoSorry⟩⟩

/-- 7. 50 satirdan uzun, `by sorry` stub'li, Palomar oznitelikli, tip denetimli ve aksiyomsuz PR kabul edilir. -/
theorem policyPass_accepts_external_palomar (inp : PolicyInput)
    (hLines : inp.proofLines > 50)
    (hSorry : inp.hasSorryStub = true)
    (hPalomar : inp.hasPalomarFormalProofAttr = true)
    (hTypeOf : inp.hasTypeOfCheck = true)
    (hNoAx : inp.forbiddenAxiomCount = 0) :
    policyPass inp = true := by
  exact (policyPass_iff_spec inp).mpr ⟨hNoAx, Or.inr ⟨hLines, hSorry, hPalomar, hTypeOf⟩⟩

/-- 8. Harici modda (`proofLines > 50`) satir sayisi artsa da gecerlilik korunur (monotonluk). -/
theorem policyPass_monotone_in_lines_external (inp : PolicyInput) (extra : Nat)
    (hLines : inp.proofLines > 50)
    (hPass : policyPass inp = true) :
    policyPass { inp with proofLines := inp.proofLines + extra } = true := by
  have hSpec := (policyPass_iff_spec inp).mp hPass
  rcases hSpec with ⟨hNoAx, hDisj⟩
  cases hDisj with
  | inl hIn => exact False.elim (Nat.not_le_of_gt hLines hIn.1)
  | inr hEx =>
    have hNewLines : inp.proofLines + extra > 50 :=
      Nat.lt_of_lt_of_le hLines (Nat.le_add_right inp.proofLines extra)
    exact (policyPass_iff_spec { inp with proofLines := inp.proofLines + extra }).mpr
      ⟨hNoAx, Or.inr ⟨hNewLines, hEx.2⟩⟩

/-- 9. Ek guvence: 50 satir veya kisa ispatta `by sorry` birakilirsa reddedilir. -/
theorem policyPass_rejects_short_sorry (inp : PolicyInput)
    (hLines : inp.proofLines ≤ 50) (hSorry : inp.hasSorryStub = true) :
    policyPass inp = false := by
  apply policyPass_false_of_not_spec
  intro ⟨_, hDisj⟩
  cases hDisj with
  | inl hIn =>
    have hContra : true = false := Eq.trans (Eq.symm hSorry) hIn.2
    cases hContra
  | inr hEx => exact Nat.not_lt_of_ge hLines hEx.1

/-- 10. Ek guvence: `policyPass = true` ancak ve ancak `Verdict` kabul dallarindan biri doner. -/
theorem policyPass_eq_true_iff_verdict_accept (inp : PolicyInput) :
    policyPass inp = true ↔
      (evaluatePolicy inp = .acceptInline ∨ evaluatePolicy inp = .acceptExternal) := by
  unfold policyPass
  cases h : evaluatePolicy inp with
  | acceptInline => exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
  | acceptExternal => exact ⟨fun _ => Or.inr rfl, fun _ => rfl⟩
  | reject =>
    constructor
    · intro hFalse
      cases hFalse
    · intro hOr
      cases hOr with
      | inl h1 => cases h1
      | inr h2 => cases h2

end FormalConjecturesPRPolicy

#print axioms FormalConjecturesPRPolicy.policyPass_iff_spec
#print axioms FormalConjecturesPRPolicy.policyPass_false_of_not_spec
#print axioms FormalConjecturesPRPolicy.policyPass_rejects_long_inline
#print axioms FormalConjecturesPRPolicy.policyPass_rejects_missing_palomar
#print axioms FormalConjecturesPRPolicy.policyPass_rejects_missing_typeof
#print axioms FormalConjecturesPRPolicy.policyPass_rejects_forbidden_axiom
#print axioms FormalConjecturesPRPolicy.policyPass_accepts_short_clean
#print axioms FormalConjecturesPRPolicy.policyPass_accepts_external_palomar
#print axioms FormalConjecturesPRPolicy.policyPass_monotone_in_lines_external
#print axioms FormalConjecturesPRPolicy.policyPass_rejects_short_sorry
#print axioms FormalConjecturesPRPolicy.policyPass_eq_true_iff_verdict_accept
