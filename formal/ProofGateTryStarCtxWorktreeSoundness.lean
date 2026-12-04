-- SPDX-FileCopyrightText: 2026 AlpLab Research
-- SPDX-License-Identifier: MIT

/-
================================================================================
IS-AALPESS-8D3FFF — ProofGate TryStar ContextVar Isolation & Worktree PR Hygiene
================================================================================

NEYI KANITLAR (WHAT THIS FILE PROVES):
1. TryStar ContextVar Izolasyon Modeli (Evrensel / Polimorfik):
   - `copy_context_preserves_ambient_state`: Herhangi bir anahtar turu `alpha`,
     deger turu `beta`, ortam durumu `amb` ve yerel degistirici `mutate` icin,
     izole `copy_context()` icinde calistirilan degisiklikler ortam durumunu
     degistirmez.
   - `clean_try_finally_reset_preserves_ambient_state`: Herhangi bir `[DecidableEq alpha]`,
     ortam durumu `amb`, anahtar `k`, gecici deger `v` ve cikis durumu `raised`
     (normal cikis veya istisna) icin, temiz `try..finally: reset` (yield, walrus
     paylasimi ve finalbody sizintisi olmadan) ortam durumunu her anahtar icin korur.
   - `trystar_multihandler_isolation_preserves_ambient`: Keyfi uzunluktaki bir
     PEP 654 `except*` isleyici listesi `hs` icindeki her isleyici izole oldugunda
     (`copy_context` veya temiz `try..finally: reset`), ardisik yurutme ortam
     durumunu tum anahtarlar icin korur (liste yapisal tumevarimi).

2. SG-15 / SG-16 / SG-17 Fail-Closed Kapi Reddi (Evrensel):
   - `sg15_walrus_shared_snapshot_fail_closed`: `walrusSharedSnapshot = true` olan
     herhangi bir AST denetim girdisinde kapi, `usesCopyContext` veya
     `hasFinallyReset` true olsa bile fail-closed reddeder (`≠ .accept`).
   - `sg16_generator_yield_suspension_fail_closed`: `hasGeneratorYield = true` olan
     herhangi bir AST denetim girdisinde kapi fail-closed reddeder (`≠ .accept`).
   - `sg17_finalbody_leak_fail_closed`: `hasFinalbodyLeak = true` olan herhangi bir
     AST denetim girdisinde kapi fail-closed reddeder (`≠ .accept`).
   - `gate_accept_implies_no_sg15_sg16_sg17_and_isolated`: Kapinin `.accept` donmesi
     SG-15, SG-16, SG-17 ve cozulmemis mutasyonun hepsinin `false` olmasini ve en az
     bir gecerli izolasyon mekanizmasinin (`copy_context` veya `finally: reset`)
     bulunmasini zorunlu kilar.

3. Izole Git Worktree PR Hijyeni / Kontaminasyon Imkansizligi (Evrensel):
   - `worktree_contamination_impossibility`: Temiz `HEAD` agaci uzerinden yalnizca
     `inAllowlist` ile secilen dosyalar aktarildiginda, `inAllowlist p = false` olan
     hicbir dosya (orn. kirli ana agactaki bozuk `__init__.py`) hedef PR dalina
     sizamaz; hedef dalda `cleanHead p` korunur.
   - `worktree_dirty_file_strictly_excluded`: Allowlist disindaki ve ana agacta
     kirletilmis (`dirtyMain p ≠ cleanHead p`) herhangi bir dosya hedef PR dalinda
     kesinlikle kirli surumuyle yer almaz.
   - `worktree_allowlist_completeness`: Allowlist icindeki her dosya (`inAllowlist p = true`)
     hedef PR dalina tam olarak kaynak agactaki icerigiyle aktarilir.

NEYI KANITLAMAZ (WHAT THIS FILE DOES NOT PROVE):
1. CPython 3.11+ yorumlayicisinin C-seviyesi `contextvars` bellek yonetimini,
   GC/refcount davranisini veya C-uzantilarinin ham bellek mutasyonlarini kanitlamaz.
2. Python AST ziyaretcisinin (`trystar_contextvar_gate.py` / `trystar_pep654_v23_ast_visitor.py`)
   gercek kaynak koddan `TryStarAuditInput` bayraklarini eksiksiz cikardigini
   (parser/frontend dogrulugunu) kanitlamaz; bu dosya soyut karar modelinin ve
   izolasyon semantiginin saglamligini kanitlar.
3. Yerel disk, git binary (`git worktree add`), dosya sistemi symlink/izin hatalari
   veya ag/GitHub push katmanindaki isletim sistemi hatalarini kanitlamaz.
4. Dinamik `eval`/`exec`, monkey-patching veya runtime reflection ile olusturulan
   statik olarak gorunmeyen ContextVar erisimlerini kapsamaz.

Derleme profili: Pure-Init Lean 4.36.0, sifir Mathlib import, --trust=0,
-DwarningAsError=true, sifir sorry, sifir ozel axiom, sifir native_decide.
-/

namespace ProofGateTryStarCtxWorktreeSoundness

/-! ## 1. TryStar ContextVar Izolasyon Modeli -/

/-- Bir ContextVar deposu: anahtardan degere toplam fonksiyon. -/
abbrev CtxStore (alpha beta : Type) := alpha -> beta

/-- Tek bir anahtarin degerini guncelleyen saf depo guncellemesi. -/
def updateCtx {alpha beta : Type} [DecidableEq alpha]
    (s : CtxStore alpha beta) (k : alpha) (v : beta) : CtxStore alpha beta :=
  fun x => if x = k then v else s x

/-- `copy_context().run(...)` yurutme sonucu: ortam ve izole kopya ayridir. -/
structure CopyContextOutcome (alpha beta : Type) where
  ambient : CtxStore alpha beta
  isolated : CtxStore alpha beta

/-- Izole `copy_context()` calistirmasi: mutasyon yalnizca kopya uzerinde calisir. -/
def runCopyContext {alpha beta : Type}
    (amb : CtxStore alpha beta)
    (mutate : CtxStore alpha beta -> CtxStore alpha beta) :
    CopyContextOutcome alpha beta :=
  { ambient := amb, isolated := mutate amb }

/-- Temiz `try..finally: var.reset(token)` yurutmesi (yield/walrus/finalbody sizintisi yok).
    Hem normal cikista (`raised = false`) hem istisna cikisinda (`raised = true`) reset calisir. -/
def evalCleanTryFinally {alpha beta : Type} [DecidableEq alpha]
    (amb : CtxStore alpha beta) (k : alpha) (v : beta) (raised : Bool) :
    CtxStore alpha beta :=
  let saved := amb k
  let during := updateCtx amb k v
  match raised with
  | false => updateCtx during k saved
  | true => updateCtx during k saved

/-- Bir PEP 654 `except*` isleyicisinin izolasyon modeli. -/
inductive HandlerSpec (alpha beta : Type) where
  | copyContext (mutate : CtxStore alpha beta -> CtxStore alpha beta)
  | cleanTryFinally (k : alpha) (v : beta) (raised : Bool)
  | unguardedMutation (k : alpha) (v : beta)

/-- Isleyicinin guvenli izolasyon sinifinda olup olmadigi. -/
def HandlerIsolated {alpha beta : Type} : HandlerSpec alpha beta -> Prop
  | .copyContext _ => True
  | .cleanTryFinally _ _ _ => True
  | .unguardedMutation _ _ => False

/-- Tek bir `except*` isleyicisinin ortam deposu uzerindeki etkisi. -/
def evalHandler {alpha beta : Type} [DecidableEq alpha]
    (amb : CtxStore alpha beta) : HandlerSpec alpha beta -> CtxStore alpha beta
  | .copyContext mutate => (runCopyContext amb mutate).ambient
  | .cleanTryFinally k v raised => evalCleanTryFinally amb k v raised
  | .unguardedMutation k v => updateCtx amb k v

/-- Bir `TryStar` blogundaki tum `except*` isleyicilerinin sirali yurutmesi. -/
def evalTryStar {alpha beta : Type} [DecidableEq alpha]
    (amb : CtxStore alpha beta) : List (HandlerSpec alpha beta) -> CtxStore alpha beta
  | [] => amb
  | h :: hs => evalTryStar (evalHandler amb h) hs

/-- Teorem 1 (Evrensel): Izole `copy_context()` calistirmasi tum durumlar ve
    mutasyonlar icin ortam ContextVar durumunu birebir korur. -/
theorem copy_context_preserves_ambient_state
    {alpha beta : Type}
    (amb : CtxStore alpha beta)
    (mutate : CtxStore alpha beta -> CtxStore alpha beta)
    (x : alpha) :
    (runCopyContext amb mutate).ambient x = amb x :=
  rfl

/-- Teorem 2 (Evrensel): Temiz `try..finally: reset` hem normal hem istisna
    akisinda tum anahtarlar icin ortam ContextVar durumunu korur. -/
theorem clean_try_finally_reset_preserves_ambient_state
    {alpha beta : Type} [DecidableEq alpha]
    (amb : CtxStore alpha beta)
    (k : alpha) (v : beta) (raised : Bool) (x : alpha) :
    evalCleanTryFinally amb k v raised x = amb x := by
  cases raised <;> simp only [evalCleanTryFinally, updateCtx] <;> by_cases h : x = k
  · subst h; simp
  · simp [h]
  · subst h; simp
  · simp [h]

/-- Yardimci evrensel lemma: Tek bir izole isleyici ortam durumunu noktasal korur. -/
theorem isolated_handler_preserves_ambient
    {alpha beta : Type} [DecidableEq alpha]
    (amb : CtxStore alpha beta)
    (hSpec : HandlerSpec alpha beta)
    (hIso : HandlerIsolated hSpec)
    (x : alpha) :
    evalHandler amb hSpec x = amb x := by
  cases hSpec with
  | copyContext mutate =>
      exact copy_context_preserves_ambient_state amb mutate x
  | cleanTryFinally k v raised =>
      exact clean_try_finally_reset_preserves_ambient_state amb k v raised x
  | unguardedMutation _ _ =>
      exact False.elim hIso

/-- Yardimci evrensel lemma: Noktasal esit ortam depolarinda `evalHandler` ayni sonucu verir. -/
theorem evalHandler_congr
    {alpha beta : Type} [DecidableEq alpha]
    {amb1 amb2 : CtxStore alpha beta}
    (hEq : forall x, amb1 x = amb2 x)
    (hSpec : HandlerSpec alpha beta)
    (hIso : HandlerIsolated hSpec)
    (x : alpha) :
    evalHandler amb1 hSpec x = evalHandler amb2 hSpec x := by
  rw [isolated_handler_preserves_ambient amb1 hSpec hIso x]
  rw [isolated_handler_preserves_ambient amb2 hSpec hIso x]
  exact hEq x

/-- Teorem 3 (Evrensel): Keyfi sayida izole `except*` isleyicisinden olusan bir
    PEP 654 `TryStar` blogu ortam ContextVar durumunu tum anahtarlar icin korur. -/
theorem trystar_multihandler_isolation_preserves_ambient
    {alpha beta : Type} [DecidableEq alpha]
    (hs : List (HandlerSpec alpha beta))
    (hAll : forall h, h ∈ hs -> HandlerIsolated h) :
    forall (amb : CtxStore alpha beta) (x : alpha),
      evalTryStar amb hs x = amb x := by
  induction hs with
  | nil =>
      intro amb x
      rfl
  | cons h tail ih =>
      intro amb x
      have hHead : HandlerIsolated h := hAll h (List.mem_cons_self ..)
      have hTail : forall h', h' ∈ tail -> HandlerIsolated h' := by
        intro h' hMem
        exact hAll h' (List.mem_cons_of_mem h hMem)
      change evalTryStar (evalHandler amb h) tail x = amb x
      rw [ih hTail (evalHandler amb h) x]
      exact isolated_handler_preserves_ambient amb h hHead x

/-! ## 2. SG-15 / SG-16 / SG-17 Fail-Closed Kapi Modeli -/

/-- Statik AST kapisinin red nedenleri. -/
inductive RejectReason where
  | sg15WalrusSharedSnapshot
  | sg16GeneratorYieldSuspension
  | sg17FinalbodyLeak
  | unresolvedContextMutation
  | missingIsolation
  deriving DecidableEq, Repr

/-- Kapi karari: kabul veya nedenli red. -/
inductive GateVerdict where
  | accept
  | reject (reason : RejectReason)
  deriving DecidableEq, Repr

/-- ProofGate TryStar ContextVar statik AST denetim girdisi.
    `handlerCount` ve `nestingDepth` sinirsiz `Nat` alanlaridir. -/
structure TryStarAuditInput where
  handlerCount : Nat
  nestingDepth : Nat
  usesCopyContext : Bool
  hasFinallyReset : Bool
  walrusSharedSnapshot : Bool
  hasGeneratorYield : Bool
  hasFinalbodyLeak : Bool
  unresolvedMutation : Bool
  deriving DecidableEq, Repr

/-- Fail-closed TryStar ContextVar kapisi.
    SG-15, SG-16 ve SG-17 ihlalleri izolasyon bayraklarindan once denetlenir ve reddedilir. -/
def evalTryStarGate (inp : TryStarAuditInput) : GateVerdict :=
  if inp.walrusSharedSnapshot then
    .reject .sg15WalrusSharedSnapshot
  else if inp.hasGeneratorYield then
    .reject .sg16GeneratorYieldSuspension
  else if inp.hasFinalbodyLeak then
    .reject .sg17FinalbodyLeak
  else if inp.unresolvedMutation then
    .reject .unresolvedContextMutation
  else if inp.usesCopyContext || inp.hasFinallyReset then
    .accept
  else
    .reject .missingIsolation

/-- Teorem 4 (Evrensel): SG-15 walrus paylasimli snapshot durumunda kapi tum
    girdiler icin fail-closed reddeder (`evalTryStarGate inp ≠ .accept`). -/
theorem sg15_walrus_shared_snapshot_fail_closed
    (inp : TryStarAuditInput)
    (hSg15 : inp.walrusSharedSnapshot = true) :
    evalTryStarGate inp ≠ .accept := by
  unfold evalTryStarGate
  rw [hSg15]
  intro hContra
  cases hContra

/-- Teorem 5 (Evrensel): SG-16 generator yield askiya alma durumunda kapi tum
    girdiler icin fail-closed reddeder (`evalTryStarGate inp ≠ .accept`). -/
theorem sg16_generator_yield_suspension_fail_closed
    (inp : TryStarAuditInput)
    (hSg16 : inp.hasGeneratorYield = true) :
    evalTryStarGate inp ≠ .accept := by
  unfold evalTryStarGate
  cases h15 : inp.walrusSharedSnapshot
  · rw [hSg16]
    intro hContra
    cases hContra
  · intro hContra
    cases hContra

/-- Teorem 6 (Evrensel): SG-17 finalbody sizintisi durumunda kapi tum girdiler
    icin fail-closed reddeder (`evalTryStarGate inp ≠ .accept`). -/
theorem sg17_finalbody_leak_fail_closed
    (inp : TryStarAuditInput)
    (hSg17 : inp.hasFinalbodyLeak = true) :
    evalTryStarGate inp ≠ .accept := by
  unfold evalTryStarGate
  cases h15 : inp.walrusSharedSnapshot
  · cases h16 : inp.hasGeneratorYield
    · rw [hSg17]
      intro hContra
      cases hContra
    · intro hContra
      cases hContra
  · intro hContra
    cases hContra

/-- Teorem 7 (Evrensel): Kapinin `.accept` donmesi SG-15, SG-16, SG-17 ve
    cozulmemis mutasyonun yoklugunu ve gecerli izolasyonu zorunlu kilar. -/
theorem gate_accept_implies_no_sg15_sg16_sg17_and_isolated
    (inp : TryStarAuditInput)
    (hAcc : evalTryStarGate inp = .accept) :
    inp.walrusSharedSnapshot = false ∧
    inp.hasGeneratorYield = false ∧
    inp.hasFinalbodyLeak = false ∧
    inp.unresolvedMutation = false ∧
    (inp.usesCopyContext = true ∨ inp.hasFinallyReset = true) := by
  unfold evalTryStarGate at hAcc
  cases h15 : inp.walrusSharedSnapshot <;> rw [h15] at hAcc
  · cases h16 : inp.hasGeneratorYield <;> rw [h16] at hAcc
    · cases h17 : inp.hasFinalbodyLeak <;> rw [h17] at hAcc
      · cases hUnres : inp.unresolvedMutation <;> rw [hUnres] at hAcc
        · cases hCopy : inp.usesCopyContext <;> cases hFin : inp.hasFinallyReset <;>
            simp [hCopy, hFin] at hAcc
          · exact ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩
          · exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
          · exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
        · cases hAcc
      · cases hAcc
    · cases hAcc
  · cases hAcc

/-! ## 3. Izole Git Worktree PR Hijyeni (Worktree Contamination Impossibility) -/

/-- Bir Git calisma agaci: dosya yolundan opsiyonel icerige toplam fonksiyon. -/
abbrev RepoTree (Path Content : Type) := Path -> Option Content

/-- Temiz `HEAD` uzerinde yalnizca `inAllowlist` icindeki yollari kirli ana agactan
    hedef izole PR worktree dalina aktaran saf transfer operatoru. -/
def transferAllowlist {Path Content : Type}
    (cleanHead dirtyMain : RepoTree Path Content)
    (inAllowlist : Path -> Bool) : RepoTree Path Content :=
  fun p => if inAllowlist p then dirtyMain p else cleanHead p

/-- Teorem 8 (Evrensel — Worktree Contamination Impossibility):
    Allowlist disindaki herhangi bir dosya (`inAllowlist p = false`, orn. kirli
    ana agactaki bozuk `__init__.py`), hedef PR dalinda kesinlikle temiz `HEAD`
    durumunu korur; kirli ana agactan sizma imkansizdir. -/
theorem worktree_contamination_impossibility
    {Path Content : Type}
    (cleanHead dirtyMain : RepoTree Path Content)
    (inAllowlist : Path -> Bool)
    (p : Path)
    (hNotAllowed : inAllowlist p = false) :
    transferAllowlist cleanHead dirtyMain inAllowlist p = cleanHead p := by
  unfold transferAllowlist
  rw [hNotAllowed]
  rfl

/-- Teorem 9 (Evrensel): Allowlist disinda olup kirli ana agacta degistirilmis
    (`dirtyMain p ≠ cleanHead p`) hicbir dosya hedef PR dalina kirli icerigiyle
    gecemez. -/
theorem worktree_dirty_file_strictly_excluded
    {Path Content : Type}
    (cleanHead dirtyMain : RepoTree Path Content)
    (inAllowlist : Path -> Bool)
    (p : Path)
    (hNotAllowed : inAllowlist p = false)
    (hDirty : dirtyMain p ≠ cleanHead p) :
    transferAllowlist cleanHead dirtyMain inAllowlist p ≠ dirtyMain p := by
  rw [worktree_contamination_impossibility cleanHead dirtyMain inAllowlist p hNotAllowed]
  intro hEq
  exact hDirty hEq.symm

/-- Teorem 10 (Evrensel): Allowlist icindeki her dosya hedef PR dalina tam olarak
    aktarilir. -/
theorem worktree_allowlist_completeness
    {Path Content : Type}
    (cleanHead dirtyMain : RepoTree Path Content)
    (inAllowlist : Path -> Bool)
    (p : Path)
    (hAllowed : inAllowlist p = true) :
    transferAllowlist cleanHead dirtyMain inAllowlist p = dirtyMain p := by
  unfold transferAllowlist
  rw [hAllowed]
  rfl

/-! ## 4. Axiom Denetimi (#print axioms) -/

#print axioms copy_context_preserves_ambient_state
#print axioms clean_try_finally_reset_preserves_ambient_state
#print axioms trystar_multihandler_isolation_preserves_ambient
#print axioms sg15_walrus_shared_snapshot_fail_closed
#print axioms sg16_generator_yield_suspension_fail_closed
#print axioms sg17_finalbody_leak_fail_closed
#print axioms gate_accept_implies_no_sg15_sg16_sg17_and_isolated
#print axioms worktree_contamination_impossibility
#print axioms worktree_dirty_file_strictly_excluded
#print axioms worktree_allowlist_completeness

end ProofGateTryStarCtxWorktreeSoundness
