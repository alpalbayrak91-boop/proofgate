/-!
SPDX-FileCopyrightText: 2026 AlpLab Research
SPDX-License-Identifier: MIT

ProofGateTryStarContextVarV23Soundness.lean
Operational semantics of PEP 654 ExceptionGroup subgroup split-and-reraise,
SG-12..SG-17 bypass witnesses (walrus receiver/alias, inline container subscript,
functools.partial bound callables, walrus shared copy_context, generator yield
suspension inside try/finally, TryStar.finalbody & nested TryStar reraise),
and universal inductive non-interference & dynamic-subsequence soundness proofs
for ProofGate PG-OCEMI-TRYSTAR-CTX-01 v2.3.0 (EYLEM-737-12020750).

Pure-Init Lean 4.36.0 module (zero external imports, set_option autoImplicit false,
set_option warningAsError true, zero sorryAx, zero Classical.choice, zero Quot.sound,
only [propext] or zero axioms, zero decide tactics, zero ASCII-36 characters).
-/

set_option autoImplicit false
set_option warningAsError true

namespace ProofGateTryStarV23

/-- Store mapping canonical ContextVar identifiers (`Nat`) to runtime values (`Nat`). -/
abbrev Store := Nat → Nat

/-- Indexed family of named `contextvars.Context` snapshots (`cid : Nat`). -/
abbrev NamedCtxBank := Nat → Store

/-- CPython 3.11+ execution state with active ambient context and named `Context` bank. -/
structure ExecState23 where
  ambient   : Store
  namedBank : NamedCtxBank

def updateStore (s : Store) (k v : Nat) : Store :=
  fun x => if x = k then v else s x

def updateBank (b : NamedCtxBank) (cid : Nat) (s : Store) : NamedCtxBank :=
  fun c => if c = cid then s else b c

/-- Pure-Init structural receiver AST covering direct names, attributes, PEP 572 walrus `(a := expr)` (SG-12),
    inline sequence subscripts `[ROLE, ...][idx]` (SG-13a), and inline mapping subscripts `{"k": [ROLE]}["k"]` (SG-13b). -/
inductive ReceiverExpr23 where
  | directVar (k : Nat)
  | attrChain (base : ReceiverExpr23)
  | walrusReceiver (lhs : Nat) (inner : ReceiverExpr23)
  | inlineSeqHead (head : ReceiverExpr23) (rest : ReceiverExpr23)
  | inlineSeqStep (skipped : ReceiverExpr23) (nextSub : ReceiverExpr23)
  | inlineSeqOutOfBounds
  | inlineDictEmpty (lookupKey : Nat)
  | inlineDictPut (entryKey : Nat) (entryVal : ReceiverExpr23) (rest : ReceiverExpr23) (lookupKey : Nat)
  deriving Repr, DecidableEq

/-- Structurally recursive canonical ContextVar slot resolver (primitive eliminator only, zero WF axioms). -/
def resolveReceiver23 : ReceiverExpr23 → Option Nat
  | .directVar k                    => some k
  | .attrChain base                 => resolveReceiver23 base
  | .walrusReceiver _ inn           => resolveReceiver23 inn
  | .inlineSeqHead h _              => resolveReceiver23 h
  | .inlineSeqStep _ nextSub        => resolveReceiver23 nextSub
  | .inlineSeqOutOfBounds           => none
  | .inlineDictEmpty _              => none
  | .inlineDictPut ek ev rest lk    =>
      if ek = lk then resolveReceiver23 ev else resolveReceiver23 rest

/-- Higher-order callable expressions capable of reading or mutating a ContextVar
    (SG-13c dict callable subscript, SG-14 functools.partial). -/
inductive CallableExpr23 where
  | boundSet (rcvr : ReceiverExpr23) (val : Nat)
  | boundGet (rcvr : ReceiverExpr23)
  | walrusCallable (lhs : Nat) (inner : CallableExpr23)
  | inlineDictCallEmpty (lookupKey : Nat)
  | inlineDictCallPut (entryKey : Nat) (entryFn : CallableExpr23) (rest : CallableExpr23) (lookupKey : Nat)
  | functoolsPartialSet (rcvr : ReceiverExpr23) (boundVal : Nat)
  | functoolsPartialGet (rcvr : ReceiverExpr23)
  deriving Repr, DecidableEq

inductive ResolvedEffect23 where
  | writeSlot (k : Nat) (v : Nat)
  | readSlot (k : Nat)
  | unresolved
  deriving Repr, DecidableEq

def resolveCallable23 : CallableExpr23 → ResolvedEffect23
  | .boundSet rcvr v =>
      match resolveReceiver23 rcvr with
      | some k => .writeSlot k v
      | none   => .unresolved
  | .boundGet rcvr =>
      match resolveReceiver23 rcvr with
      | some k => .readSlot k
      | none   => .unresolved
  | .walrusCallable _ inner => resolveCallable23 inner
  | .inlineDictCallEmpty _ => .unresolved
  | .inlineDictCallPut ek fn rest lk =>
      if ek = lk then resolveCallable23 fn else resolveCallable23 rest
  | .functoolsPartialSet rcvr v =>
      match resolveReceiver23 rcvr with
      | some k => .writeSlot k v
      | none   => .unresolved
  | .functoolsPartialGet rcvr =>
      match resolveReceiver23 rcvr with
      | some k => .readSlot k
      | none   => .unresolved

/-- Execution context target for `.run(...)` or `TaskGroup.create_task(..., context=...)` (SG-15). -/
inductive RunCtxMode23 where
  | directAmbient
  | ephemeralCopy
  | sharedNamed (cid : Nat)
  | walrusSharedCopy (cid : Nat)
  | freshPerClauseCopy (cid : Nat)
  deriving Repr, DecidableEq

/-- Suspension discipline inside `tok = var.set(v); try: ... finally: var.reset(tok)` (SG-16). -/
inductive SuspensionDiscipline23 where
  | syncNoYield
  | generatorYieldUnclosed
  | generatorYieldWithClosing
  deriving Repr, DecidableEq

/-- Complete token/receiver/finally/suspension guard for `try ... finally: var.reset(tok)`. -/
structure ResetGuard23 where
  tokAndBaseIntact   : Bool
  finallyNonAborting : Bool
  discipline         : SuspensionDiscipline23
  deriving Repr, DecidableEq

def suspensionSafe23 : SuspensionDiscipline23 → Bool
  | .syncNoYield               => true
  | .generatorYieldUnclosed    => false
  | .generatorYieldWithClosing => true

def resetRestores23 (g : ResetGuard23) : Bool :=
  g.tokAndBaseIntact && g.finallyNonAborting && suspensionSafe23 g.discipline

/-- Unified statement/expression operation inside an `except*` clause or `finally:` block. -/
inductive Op23 where
  | invokeCallable (mode : RunCtxMode23) (call : CallableExpr23)
  | guardedTryFinally (g : ResetGuard23) (rcvr : ReceiverExpr23) (v : Nat)
  deriving Repr, DecidableEq

/-- Operational semantics of a single `Op23` under CPython 3.11+ PEP 654 / PEP 567. -/
def stepOp23 (st : ExecState23) : Op23 → ExecState23
  | .invokeCallable mode call =>
      match resolveCallable23 call with
      | .writeSlot k v =>
          match mode with
          | .directAmbient          => { st with ambient := updateStore st.ambient k v }
          | .ephemeralCopy          => st
          | .sharedNamed cid        => { st with namedBank := updateBank st.namedBank cid (updateStore (st.namedBank cid) k v) }
          | .walrusSharedCopy cid   => { st with namedBank := updateBank st.namedBank cid (updateStore st.ambient k v) }
          | .freshPerClauseCopy cid => { st with namedBank := updateBank st.namedBank cid (updateStore st.ambient k v) }
      | .readSlot _ =>
          match mode with
          | .walrusSharedCopy cid   => { st with namedBank := updateBank st.namedBank cid st.ambient }
          | .freshPerClauseCopy cid => { st with namedBank := updateBank st.namedBank cid st.ambient }
          | _                       => st
      | .unresolved => st
  | .guardedTryFinally g rcvr v =>
      match resolveReceiver23 rcvr with
      | some k =>
          match resetRestores23 g with
          | true  => st
          | false => { st with ambient := updateStore st.ambient k v }
      | none => st

/-- Value observed by a read operation in state `st` (`none` for write/no-op). -/
def observeOp23 (st : ExecState23) : Op23 → Option Nat
  | .invokeCallable mode call =>
      match resolveCallable23 call with
      | .readSlot k =>
          match mode with
          | .directAmbient          => some (st.ambient k)
          | .ephemeralCopy          => some (st.ambient k)
          | .sharedNamed cid        => some (st.namedBank cid k)
          | .walrusSharedCopy _     => some (st.ambient k)
          | .freshPerClauseCopy _   => some (st.ambient k)
      | _ => none
  | .guardedTryFinally _ _ _ => none

def execSeq23 : List Op23 → ExecState23 → ExecState23
  | [], st         => st
  | op :: rest, st => execSeq23 rest (stepOp23 st op)

/-- Static channel tags tracked by PG-OCEMI-TRYSTAR-CTX-01 v2.3.0. -/
inductive ChannelTag23 where
  | amb (k : Nat)
  | named (cid : Nat) (k : Nat)
  deriving Repr, DecidableEq

def escapingTags23 : Op23 → List ChannelTag23
  | .invokeCallable mode call =>
      match resolveCallable23 call with
      | .writeSlot k _ =>
          match mode with
          | .directAmbient          => [.amb k]
          | .ephemeralCopy          => []
          | .sharedNamed cid        => [.named cid k]
          | .walrusSharedCopy cid   => [.named cid k]
          | .freshPerClauseCopy cid => [.named cid k]
      | _ => []
  | .guardedTryFinally g rcvr _ =>
      match resolveReceiver23 rcvr with
      | some k =>
          match resetRestores23 g with
          | true  => []
          | false => [.amb k]
      | none => []

def readTags23 : Op23 → List ChannelTag23
  | .invokeCallable mode call =>
      match resolveCallable23 call with
      | .readSlot k =>
          match mode with
          | .directAmbient          => [.amb k]
          | .ephemeralCopy          => [.amb k]
          | .sharedNamed cid        => [.amb k, .named cid k]
          | .walrusSharedCopy _     => [.amb k]
          | .freshPerClauseCopy _   => [.amb k]
      | _ => []
  | .guardedTryFinally _ _ _ => []

def writeTags23 : Op23 → List ChannelTag23
  | .invokeCallable mode call =>
      match resolveCallable23 call with
      | .writeSlot k _ =>
          match mode with
          | .directAmbient          => [.amb k]
          | .ephemeralCopy          => [.amb k]
          | .sharedNamed cid        => [.named cid k]
          | .walrusSharedCopy cid   => [.amb k, .named cid k]
          | .freshPerClauseCopy _   => [.amb k]
      | _ => []
  | .guardedTryFinally _ rcvr _ =>
      match resolveReceiver23 rcvr with
      | some k => [.amb k]
      | none   => []

def tagInList (t : ChannelTag23) : List ChannelTag23 → Bool
  | [] => false
  | x :: xs => if t = x then true else tagInList t xs

def disjointTags (prior : List ChannelTag23) : List ChannelTag23 → Bool
  | [] => true
  | t :: ts => (!tagInList t prior) && disjointTags prior ts

/-- Static v2.3.0 sequential RAW/WAW hazard checker starting from `prior` unrestored writes. -/
def v23AcceptsFrom (prior : List ChannelTag23) : List Op23 → Bool
  | [] => true
  | op :: rest =>
      disjointTags prior (readTags23 op) &&
      disjointTags prior (writeTags23 op) &&
      v23AcceptsFrom (prior ++ escapingTags23 op) rest

/-- SG-17a: Static acceptance of a `TryStar` block (`handlers ++ finalbody`). -/
def v23AcceptsTryStar (handlers finalOps : List Op23) : Bool :=
  v23AcceptsFrom [] (handlers ++ finalOps)

/-- SG-17b: Static acceptance of a nested `TryStar` inside an outer `TryStar` body
    where unhandled exception subgroups re-raise into `outerHandlers` and `outerFinal`. -/
def v23AcceptsNestedTryStar (innerHandlers innerFinal outerHandlers outerFinal : List Op23) : Bool :=
  v23AcceptsFrom [] (innerHandlers ++ innerFinal ++ outerHandlers ++ outerFinal)

/-- Observational non-interference predicate comparing against synchronized initial state `st0`. -/
def obsMatchesInit23 (st0 st : ExecState23) : List Op23 → Prop
  | [] => True
  | op :: rest =>
      observeOp23 st op = observeOp23 st0 op ∧
      obsMatchesInit23 st0 (stepOp23 st op) rest

-- ============================================================================
-- PEP 654 ExceptionGroup Subgroup Split & Remainder Semantics
-- ============================================================================

abbrev SubgroupMask := Nat → Bool

def splitMatched (eg pred : SubgroupMask) : SubgroupMask :=
  fun e => eg e && pred e

def splitUnhandled (eg pred : SubgroupMask) : SubgroupMask :=
  fun e => eg e && (!pred e)

structure Clause23 where
  hasActive : Bool
  op        : Op23

def unhandledAfter : List SubgroupMask → SubgroupMask → SubgroupMask
  | [], eg      => eg
  | p :: ps, eg => unhandledAfter ps (splitUnhandled eg p)

def allUnmatched : List SubgroupMask → Nat → Bool
  | [], _      => true
  | p :: ps, e => (!p e) && allUnmatched ps e

def allClauseOps : List Clause23 → List Op23
  | []      => []
  | c :: cs => c.op :: allClauseOps cs

def activeClauseOps : List Clause23 → List Op23
  | []      => []
  | c :: cs => if c.hasActive then c.op :: activeClauseOps cs else activeClauseOps cs

-- ============================================================================
-- Axiom-Free Pure-Init Conditional & Boolean Lemmas
-- ============================================================================

private theorem ite_true_eq {α : Type} {c : Prop} [inst : Decidable c] (hc : c) (t e : α) :
    (if c then t else e) = t := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hnc => exact False.elim (hnc hc)

private theorem ite_false_eq {α : Type} {c : Prop} [inst : Decidable c] (hc : ¬c) (t e : α) :
    (if c then t else e) = e := by
  cases inst with
  | isTrue hpc => exact False.elim (hc hpc)
  | isFalse _ => rfl

private theorem ne_symm_nat {a b : Nat} (h : a ≠ b) : b ≠ a :=
  fun hba => h hba.symm

private theorem bool_and_split {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> cases h <;> exact ⟨rfl, rfl⟩

private theorem bool_and_intro {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]; rfl

private theorem bool_not_true_to_false {a : Bool} (h : (!a) = true) : a = false := by
  cases a <;> cases h <;> rfl

private theorem bool_false_to_not_true {a : Bool} (h : a = false) : (!a) = true := by
  rw [h]; rfl

-- ============================================================================
-- Concrete Bypass & Counterexample Witnesses (SG-12 .. SG-17)
-- ============================================================================

def initZeroState : ExecState23 :=
  { ambient := fun _ => 0, namedBank := fun _ _ => 0 }

/-- T01 (SG-12): PEP 572 walrus receiver `(alias := ROLE).set(99)` mutates ambient `ROLE`
    and is rejected when followed by `ROLE.get()`. -/
theorem thm01_sg12_walrus_receiver_leak_and_rejected :
    let w := Op23.invokeCallable .directAmbient (.boundSet (.walrusReceiver 7 (.directVar 1)) 99)
    let r := Op23.invokeCallable .directAmbient (.boundGet (.directVar 1))
    observeOp23 (stepOp23 initZeroState w) r = some 99 ∧
    v23AcceptsFrom [] [w, r] = false := by
  exact ⟨rfl, rfl⟩

/-- T02 (SG-13): Nested inline dict/list container subscript `{"k": [ROLE]}["k"][0].set(77)`
    and dict callable subscript `{"g": ROLE.get}["g"]()` leak and are rejected. -/
theorem thm02_sg13_inline_nested_container_subscript_leak_and_rejected :
    let seqRcvr := ReceiverExpr23.inlineSeqHead (.directVar 2) .inlineSeqOutOfBounds
    let dictRcvr := ReceiverExpr23.inlineDictPut 5 seqRcvr (.inlineDictEmpty 5) 5
    let w := Op23.invokeCallable .directAmbient (.boundSet dictRcvr 77)
    let dictCall := CallableExpr23.inlineDictCallPut 8 (.boundGet (.directVar 2)) (.inlineDictCallEmpty 8) 8
    let r := Op23.invokeCallable .directAmbient dictCall
    observeOp23 (stepOp23 initZeroState w) r = some 77 ∧
    v23AcceptsFrom [] [w, r] = false := by
  exact ⟨rfl, rfl⟩

/-- T03 (SG-14): `functools.partial(ROLE.set, 55)()` mutates ambient `ROLE` and is rejected. -/
theorem thm03_sg14_functools_partial_callable_leak_and_rejected :
    let w := Op23.invokeCallable .directAmbient (.functoolsPartialSet (.directVar 3) 55)
    let r := Op23.invokeCallable .directAmbient (.functoolsPartialGet (.directVar 3))
    observeOp23 (stepOp23 initZeroState w) r = some 55 ∧
    v23AcceptsFrom [] [w, r] = false := by
  exact ⟨rfl, rfl⟩

/-- T04 (SG-15): PEP 572 walrus shared `(c := copy_context()).run(w)` followed by `c.run(r)`
    leaks across `except*` handlers via `namedBank` and is rejected. -/
theorem thm04_sg15_walrus_shared_copy_context_leak_and_rejected :
    let w := Op23.invokeCallable (.walrusSharedCopy 10) (.boundSet (.directVar 4) 88)
    let r := Op23.invokeCallable (.sharedNamed 10) (.boundGet (.directVar 4))
    observeOp23 (stepOp23 initZeroState w) r = some 88 ∧
    v23AcceptsFrom [] [w, r] = false := by
  exact ⟨rfl, rfl⟩

/-- T05 (SG-16): Unclosed generator `yield` inside `try ... finally: ROLE.reset(tok)`
    leaves `ROLE = 66` in ambient context across `next(g)` suspension and is rejected. -/
theorem thm05_sg16_generator_yield_suspension_breaks_reset_and_rejected :
    let g : ResetGuard23 := { tokAndBaseIntact := true, finallyNonAborting := true, discipline := .generatorYieldUnclosed }
    let w := Op23.guardedTryFinally g (.directVar 1) 66
    let r := Op23.invokeCallable .directAmbient (.boundGet (.directVar 1))
    observeOp23 (stepOp23 initZeroState w) r = some 66 ∧
    v23AcceptsFrom [] [w, r] = false := by
  exact ⟨rfl, rfl⟩

/-- T06 (SG-17a): Unrestored handler write leaking into `TryStar.finalbody` read is rejected. -/
theorem thm06_sg17a_finalbody_reads_handler_leak_and_rejected :
    let h := Op23.invokeCallable .directAmbient (.boundSet (.directVar 1) 42)
    let f := Op23.invokeCallable .directAmbient (.boundGet (.directVar 1))
    observeOp23 (stepOp23 initZeroState h) f = some 42 ∧
    v23AcceptsTryStar [h] [f] = false := by
  exact ⟨rfl, rfl⟩

/-- T07 (SG-17b): Nested `TryStar` handler write re-raised via unhandled subgroup into
    outer `TryStar` handler read leaks at runtime and is rejected by `v23AcceptsNestedTryStar`. -/
theorem thm07_sg17b_nested_trystar_unhandled_reraise_leak_and_rejected :
    let innerH := Op23.invokeCallable .directAmbient (.boundSet (.directVar 9) 33)
    let outerH := Op23.invokeCallable .directAmbient (.boundGet (.directVar 9))
    observeOp23 (execSeq23 [innerH] initZeroState) outerH = some 33 ∧
    v23AcceptsNestedTryStar [innerH] [] [outerH] [] = false := by
  exact ⟨rfl, rfl⟩

-- ============================================================================
-- Universal PEP 654 Subgroup Split & Zero-FP Theorems
-- ============================================================================

/-- T08: Exact PEP 654 subgroup split conservation & disjointness for all `eg`, `pred`, and `e`. -/
theorem thm08_pep654_split_partition_conservation (eg pred : SubgroupMask) (e : Nat) :
    (splitMatched eg pred e || splitUnhandled eg pred e) = eg e ∧
    (splitMatched eg pred e && splitUnhandled eg pred e) = false := by
  unfold splitMatched splitUnhandled
  cases eg e <;> cases pred e <;> exact ⟨rfl, rfl⟩

/-- T09: Inductive characterization of unhandled subgroup remainder across `N` `except*` clauses. -/
theorem thm09_pep654_multi_clause_unhandled_characterization
    (preds : List SubgroupMask) (eg : SubgroupMask) (e : Nat) :
    unhandledAfter preds eg e = (eg e && allUnmatched preds e) := by
  induction preds generalizing eg with
  | nil =>
      unfold unhandledAfter allUnmatched
      cases eg e <;> rfl
  | cons p ps ih =>
      unfold unhandledAfter allUnmatched
      rw [ih (splitUnhandled eg p)]
      unfold splitUnhandled
      cases eg e <;> cases p e <;> cases allUnmatched ps e <;> rfl

/-- T10: Ephemeral `copy_context().run(functools.partial(ROLE.set, v))` is universally state-preserving
    and accepted before any subsequent ambient read. -/
theorem thm10_zero_fp_ephemeral_copy_partial_accepted_and_safe
    (st0 : ExecState23) (k v : Nat) :
    let w := Op23.invokeCallable .ephemeralCopy (.functoolsPartialSet (.directVar k) v)
    let r := Op23.invokeCallable .directAmbient (.boundGet (.directVar k))
    stepOp23 st0 w = st0 ∧ v23AcceptsFrom [] [w, r] = true := by
  exact ⟨rfl, rfl⟩

/-- T11: Synchronous non-yielding `try ... finally: ROLE.reset(tok)` universally restores state
    and is accepted before any subsequent read. -/
theorem thm11_zero_fp_sync_no_yield_try_finally_accepted_and_safe
    (st0 : ExecState23) (k v : Nat) :
    let g : ResetGuard23 := { tokAndBaseIntact := true, finallyNonAborting := true, discipline := .syncNoYield }
    let w := Op23.guardedTryFinally g (.directVar k) v
    let r := Op23.invokeCallable .directAmbient (.boundGet (.directVar k))
    stepOp23 st0 w = st0 ∧ v23AcceptsFrom [] [w, r] = true := by
  exact ⟨rfl, rfl⟩

/-- T12: `with contextlib.closing(gen()):` forces generator `finally: ROLE.reset(tok)` before
    clause exit, preserving ambient state for all `st0, k, v` and passing `v23AcceptsFrom`. -/
theorem thm12_zero_fp_closing_guard_generator_accepted_and_safe
    (st0 : ExecState23) (k v : Nat) :
    let g : ResetGuard23 := { tokAndBaseIntact := true, finallyNonAborting := true, discipline := .generatorYieldWithClosing }
    let w := Op23.guardedTryFinally g (.directVar k) v
    let r := Op23.invokeCallable .directAmbient (.boundGet (.directVar k))
    stepOp23 st0 w = st0 ∧ v23AcceptsFrom [] [w, r] = true := by
  exact ⟨rfl, rfl⟩

/-- T13: Per-clause fresh rebound `c = copy_context(); c.run(...)` causes zero cross-clause leak
    and is accepted across arbitrary slots `k` and values `v`. -/
theorem thm13_zero_fp_per_clause_rebound_ctx_accepted_and_safe
    (st0 : ExecState23) (cid k v : Nat) :
    let w := Op23.invokeCallable (.freshPerClauseCopy cid) (.boundSet (.directVar k) v)
    let r := Op23.invokeCallable (.freshPerClauseCopy cid) (.boundGet (.directVar k))
    observeOp23 (stepOp23 st0 w) r = some (st0.ambient k) ∧
    v23AcceptsFrom [] [w, r] = true := by
  exact ⟨rfl, rfl⟩

/-- T14: Disjoint ContextVar slots (`k1 ≠ k2`) are universally non-interfering and accepted. -/
theorem thm14_zero_fp_disjoint_slots_accepted_and_noninterfering
    (st0 : ExecState23) (k1 k2 v : Nat) (hne : k1 ≠ k2) :
    let w := Op23.invokeCallable .directAmbient (.boundSet (.directVar k1) v)
    let r := Op23.invokeCallable .directAmbient (.boundGet (.directVar k2))
    observeOp23 (stepOp23 st0 w) r = some (st0.ambient k2) ∧
    v23AcceptsFrom [] [w, r] = true := by
  have h21 : k2 ≠ k1 := ne_symm_nat hne
  refine ⟨?_, ?_⟩
  · change some (if k2 = k1 then v else st0.ambient k2) = some (st0.ambient k2)
    rw [ite_false_eq h21]
  · have htag : ChannelTag23.amb k2 ≠ ChannelTag23.amb k1 := fun heq => h21 (ChannelTag23.amb.inj heq)
    change (true && true && ((!(if ChannelTag23.amb k2 = ChannelTag23.amb k1 then true else false) && true) && true && true)) = true
    rw [ite_false_eq htag]
    rfl

-- ============================================================================
-- Universal Inductive Soundness Theorems (T15 .. T20)
-- ============================================================================

private theorem tagInList_append (t : ChannelTag23) (xs ys : List ChannelTag23) :
    tagInList t (xs ++ ys) = (tagInList t xs || tagInList t ys) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      change (if t = x then true else tagInList t (rest ++ ys)) = ((if t = x then true else tagInList t rest) || tagInList t ys)
      by_cases htx : t = x
      · rw [ite_true_eq htx, ite_true_eq htx]
        rfl
      · rw [ite_false_eq htx, ite_false_eq htx, ih]

private theorem tagInList_eq_false_append (t : ChannelTag23) (xs ys : List ChannelTag23)
    (h : tagInList t (xs ++ ys) = false) :
    tagInList t xs = false ∧ tagInList t ys = false := by
  rw [tagInList_append] at h
  cases hx : tagInList t xs <;> cases hy : tagInList t ys
  · exact ⟨rfl, rfl⟩
  · rw [hx, hy] at h; cases h
  · rw [hx, hy] at h; cases h
  · rw [hx, hy] at h; cases h

private theorem not_in_singleton_ne {t x : ChannelTag23}
    (h : tagInList t [x] = false) : t ≠ x := by
  intro heq
  change (if t = x then true else false) = false at h
  rw [ite_true_eq heq] at h
  cases h

private theorem disjoint_head {prior : List ChannelTag23} {t : ChannelTag23} {ts : List ChannelTag23}
    (h : disjointTags prior (t :: ts) = true) :
    tagInList t prior = false ∧ disjointTags prior ts = true := by
  dsimp [disjointTags] at h
  have ⟨h1, h2⟩ := bool_and_split h
  exact ⟨bool_not_true_to_false h1, h2⟩

private theorem disjoint_mono {p1 p2 : List ChannelTag23}
    (hsub : ∀ t, tagInList t p1 = true → tagInList t p2 = true)
    (ts : List ChannelTag23)
    (hd : disjointTags p2 ts = true) :
    disjointTags p1 ts = true := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
      have ⟨ht2, hrest2⟩ := disjoint_head hd
      dsimp [disjointTags]
      apply bool_and_intro
      · apply bool_false_to_not_true
        cases ht1 : tagInList t p1 with
        | false => rfl
        | true =>
            have hc := hsub t ht1
            rw [ht2] at hc
            cases hc
      · exact ih hrest2

private theorem acceptsFrom_mono_prior {p1 p2 : List ChannelTag23} {ops : List Op23}
    (hsub : ∀ t, tagInList t p1 = true → tagInList t p2 = true)
    (hacc : v23AcceptsFrom p2 ops = true) :
    v23AcceptsFrom p1 ops = true := by
  induction ops generalizing p1 p2 with
  | nil => rfl
  | cons op rest ih =>
      dsimp [v23AcceptsFrom] at hacc ⊢
      have ⟨h12, hrest⟩ := bool_and_split hacc
      have ⟨hr, hw⟩ := bool_and_split h12
      apply bool_and_intro
      · apply bool_and_intro
        · exact disjoint_mono hsub (readTags23 op) hr
        · exact disjoint_mono hsub (writeTags23 op) hw
      · apply ih _ hrest
        intro t ht
        rw [tagInList_append] at ht ⊢
        cases hp1 : tagInList t p1 with
        | true =>
            have hp2 := hsub t hp1
            rw [hp2]
            rfl
        | false =>
            rw [hp1] at ht
            cases he : tagInList t (escapingTags23 op) with
            | false => rw [he] at ht; cases ht
            | true =>
                cases tagInList t p2 <;> rfl

/-- T15: Universal single-step channel preservation across ambient and indexed named-context bank. -/
theorem thm15_single_op_channel_preservation
    (st0 st : ExecState23) (op : Op23) :
    (∀ k,
      st.ambient k = st0.ambient k →
      tagInList (.amb k) (escapingTags23 op) = false →
      (stepOp23 st op).ambient k = st0.ambient k) ∧
    (∀ cid k,
      st.ambient k = st0.ambient k →
      st.namedBank cid k = st0.ambient k →
      tagInList (.named cid k) (escapingTags23 op) = false →
      (stepOp23 st op).namedBank cid k = st0.ambient k) := by
  refine ⟨?_, ?_⟩
  · intro k hamb hno
    cases op with
    | invokeCallable mode call =>
        dsimp [stepOp23, escapingTags23] at *
        cases hres : resolveCallable23 call with
        | writeSlot kw v =>
            rw [hres] at hno
            dsimp at hno ⊢
            cases mode with
            | directAmbient =>
                dsimp at hno ⊢
                have hne : ChannelTag23.amb k ≠ ChannelTag23.amb kw := not_in_singleton_ne hno
                have hk : k ≠ kw := fun heq => hne (congrArg ChannelTag23.amb heq)
                change (if k = kw then v else st.ambient k) = st0.ambient k
                rw [ite_false_eq hk]
                exact hamb
            | ephemeralCopy => exact hamb
            | sharedNamed _ => exact hamb
            | walrusSharedCopy _ => exact hamb
            | freshPerClauseCopy _ => exact hamb
        | readSlot kr =>
            dsimp
            cases mode <;> exact hamb
        | unresolved =>
            exact hamb
    | guardedTryFinally g rcvr v =>
        dsimp [stepOp23, escapingTags23] at *
        cases hrc : resolveReceiver23 rcvr with
        | none =>
            exact hamb
        | some kw =>
            rw [hrc] at hno
            dsimp at hno ⊢
            cases hrest : resetRestores23 g with
            | true => exact hamb
            | false =>
                rw [hrest] at hno
                dsimp at hno ⊢
                have hne : ChannelTag23.amb k ≠ ChannelTag23.amb kw := not_in_singleton_ne hno
                have hk : k ≠ kw := fun heq => hne (congrArg ChannelTag23.amb heq)
                change (if k = kw then v else st.ambient k) = st0.ambient k
                rw [ite_false_eq hk]
                exact hamb
  · intro cid k hamb hnam hno
    cases op with
    | invokeCallable mode call =>
        dsimp [stepOp23, escapingTags23] at *
        cases hres : resolveCallable23 call with
        | writeSlot kw v =>
            rw [hres] at hno
            dsimp at hno ⊢
            cases mode with
            | directAmbient => exact hnam
            | ephemeralCopy => exact hnam
            | sharedNamed cw =>
                dsimp at hno ⊢
                have hne : ChannelTag23.named cid k ≠ ChannelTag23.named cw kw := not_in_singleton_ne hno
                change (if cid = cw then updateStore (st.namedBank cw) kw v else st.namedBank cid) k = st0.ambient k
                by_cases hcid : cid = cw
                · rw [ite_true_eq hcid]
                  have hk : k ≠ kw := fun heq => hne (by rw [hcid, heq])
                  change (if k = kw then v else st.namedBank cw k) = st0.ambient k
                  rw [ite_false_eq hk, ← hcid]
                  exact hnam
                · rw [ite_false_eq hcid]
                  exact hnam
            | walrusSharedCopy cw =>
                dsimp at hno ⊢
                have hne : ChannelTag23.named cid k ≠ ChannelTag23.named cw kw := not_in_singleton_ne hno
                change (if cid = cw then updateStore st.ambient kw v else st.namedBank cid) k = st0.ambient k
                by_cases hcid : cid = cw
                · rw [ite_true_eq hcid]
                  have hk : k ≠ kw := fun heq => hne (by rw [hcid, heq])
                  change (if k = kw then v else st.ambient k) = st0.ambient k
                  rw [ite_false_eq hk]
                  exact hamb
                · rw [ite_false_eq hcid]
                  exact hnam
            | freshPerClauseCopy cw =>
                dsimp at hno ⊢
                have hne : ChannelTag23.named cid k ≠ ChannelTag23.named cw kw := not_in_singleton_ne hno
                change (if cid = cw then updateStore st.ambient kw v else st.namedBank cid) k = st0.ambient k
                by_cases hcid : cid = cw
                · rw [ite_true_eq hcid]
                  have hk : k ≠ kw := fun heq => hne (by rw [hcid, heq])
                  change (if k = kw then v else st.ambient k) = st0.ambient k
                  rw [ite_false_eq hk]
                  exact hamb
                · rw [ite_false_eq hcid]
                  exact hnam
        | readSlot kr =>
            dsimp
            cases mode with
            | directAmbient => exact hnam
            | ephemeralCopy => exact hnam
            | sharedNamed _ => exact hnam
            | walrusSharedCopy cw =>
                change (if cid = cw then st.ambient else st.namedBank cid) k = st0.ambient k
                by_cases hcid : cid = cw
                · rw [ite_true_eq hcid]; exact hamb
                · rw [ite_false_eq hcid]; exact hnam
            | freshPerClauseCopy cw =>
                change (if cid = cw then st.ambient else st.namedBank cid) k = st0.ambient k
                by_cases hcid : cid = cw
                · rw [ite_true_eq hcid]; exact hamb
                · rw [ite_false_eq hcid]; exact hnam
        | unresolved =>
            exact hnam
    | guardedTryFinally g rcvr v =>
        dsimp [stepOp23]
        cases resolveReceiver23 rcvr with
        | none => exact hnam
        | some _ =>
            dsimp
            cases resetRestores23 g <;> exact hnam

/-- T16: Universal inductive non-interference theorem over arbitrary operation sequences `ops`
    and accumulated prior unrestored channel tags `prior`. -/
theorem thm16_inductive_prior_noninterference
    (st0 : ExecState23)
    (hsync : ∀ cid k, st0.namedBank cid k = st0.ambient k)
    (ops : List Op23)
    (st : ExecState23)
    (prior : List ChannelTag23)
    (hamb_inv : ∀ k, tagInList (.amb k) prior = false → st.ambient k = st0.ambient k)
    (hnam_inv : ∀ cid k,
      tagInList (.amb k) prior = false →
      tagInList (.named cid k) prior = false →
      st.namedBank cid k = st0.ambient k)
    (hacc : v23AcceptsFrom prior ops = true) :
    obsMatchesInit23 st0 st ops := by
  induction ops generalizing st prior with
  | nil => trivial
  | cons op rest ih =>
      dsimp [v23AcceptsFrom] at hacc
      have ⟨hrw, hrest_acc⟩ := bool_and_split hacc
      have ⟨hread_disj, _⟩ := bool_and_split hrw
      refine ⟨?_, ?_⟩
      · cases op with
        | guardedTryFinally _ _ _ => rfl
        | invokeCallable mode call =>
            dsimp [observeOp23, readTags23] at hread_disj ⊢
            cases hres : resolveCallable23 call with
            | writeSlot _ _ => rfl
            | unresolved => rfl
            | readSlot kr =>
                rw [hres] at hread_disj
                dsimp at hread_disj ⊢
                cases mode with
                | directAmbient =>
                    have ⟨hamb_kr, _⟩ := disjoint_head hread_disj
                    dsimp
                    rw [hamb_inv kr hamb_kr]
                | ephemeralCopy =>
                    have ⟨hamb_kr, _⟩ := disjoint_head hread_disj
                    dsimp
                    rw [hamb_inv kr hamb_kr]
                | walrusSharedCopy _ =>
                    have ⟨hamb_kr, _⟩ := disjoint_head hread_disj
                    dsimp
                    rw [hamb_inv kr hamb_kr]
                | freshPerClauseCopy _ =>
                    have ⟨hamb_kr, _⟩ := disjoint_head hread_disj
                    dsimp
                    rw [hamb_inv kr hamb_kr]
                | sharedNamed cid =>
                    have ⟨hamb_kr, htail⟩ := disjoint_head hread_disj
                    have ⟨hnam_kr, _⟩ := disjoint_head htail
                    dsimp
                    rw [hnam_inv cid kr hamb_kr hnam_kr, hsync cid kr]
      · apply ih (stepOp23 st op) (prior ++ escapingTags23 op)
        · intro k hk_app
          have ⟨hk_p, hk_e⟩ := tagInList_eq_false_append (.amb k) prior (escapingTags23 op) hk_app
          exact (thm15_single_op_channel_preservation st0 st op).1 k (hamb_inv k hk_p) hk_e
        · intro cid k hk_amb_app hk_nam_app
          have ⟨hk_amb_p, _⟩ := tagInList_eq_false_append (.amb k) prior (escapingTags23 op) hk_amb_app
          have ⟨hk_nam_p, hk_nam_e⟩ := tagInList_eq_false_append (.named cid k) prior (escapingTags23 op) hk_nam_app
          exact (thm15_single_op_channel_preservation st0 st op).2 cid k
            (hamb_inv k hk_amb_p)
            (hnam_inv cid k hk_amb_p hk_nam_p)
            hk_nam_e
        · exact hrest_acc

/-- T17: End-to-end `N`-clause observational non-interference from any synchronized initial state `st0`. -/
theorem thm17_n_clause_trystar_noninterference
    (st0 : ExecState23) (handlers : List Op23)
    (hsync : ∀ cid k, st0.namedBank cid k = st0.ambient k)
    (hacc : v23AcceptsFrom [] handlers = true) :
    obsMatchesInit23 st0 st0 handlers := by
  exact thm16_inductive_prior_noninterference st0 hsync handlers st0 []
    (fun _ _ => rfl)
    (fun cid k _ _ => hsync cid k)
    hacc

/-- T18 (SG-17a Closure): Universal soundness of `TryStar` handlers composed with `finalbody` (`handlers ++ finalOps`). -/
theorem thm18_trystar_with_finalbody_soundness
    (st0 : ExecState23) (handlers finalOps : List Op23)
    (hsync : ∀ cid k, st0.namedBank cid k = st0.ambient k)
    (hacc : v23AcceptsTryStar handlers finalOps = true) :
    obsMatchesInit23 st0 st0 (handlers ++ finalOps) := by
  exact thm17_n_clause_trystar_noninterference st0 (handlers ++ finalOps) hsync hacc

/-- T19 (SG-17b Closure): Universal soundness of nested `TryStar` with unhandled subgroup re-raise
    into enclosing `outerHandlers` and `outerFinal`. -/
theorem thm19_nested_trystar_unhandled_reraise_soundness
    (st0 : ExecState23) (innerHandlers innerFinal outerHandlers outerFinal : List Op23)
    (hsync : ∀ cid k, st0.namedBank cid k = st0.ambient k)
    (hacc : v23AcceptsNestedTryStar innerHandlers innerFinal outerHandlers outerFinal = true) :
    obsMatchesInit23 st0 st0 (innerHandlers ++ innerFinal ++ outerHandlers ++ outerFinal) := by
  exact thm17_n_clause_trystar_noninterference st0
    (innerHandlers ++ innerFinal ++ outerHandlers ++ outerFinal) hsync hacc

private theorem activeSubseq_accepts
    (clauses : List Clause23) (prior : List ChannelTag23)
    (hacc : v23AcceptsFrom prior (allClauseOps clauses) = true) :
    v23AcceptsFrom prior (activeClauseOps clauses) = true := by
  induction clauses generalizing prior with
  | nil => rfl
  | cons c cs ih =>
      dsimp [allClauseOps, v23AcceptsFrom] at hacc
      have ⟨hrw, hrest⟩ := bool_and_split hacc
      dsimp [activeClauseOps]
      cases c.hasActive with
      | true =>
          dsimp [v23AcceptsFrom]
          apply bool_and_intro hrw
          exact ih (prior ++ escapingTags23 c.op) hrest
      | false =>
          dsimp
          apply ih prior
          apply acceptsFrom_mono_prior _ hrest
          intro t ht
          rw [tagInList_append, ht]
          rfl

/-- T20 (Static-over-Dynamic PEP 654 Split Subsequence Soundness):
    If static `v23AcceptsFrom [] (allClauseOps clauses) = true` holds across all syntactic `except*` clauses,
    then for ANY dynamic runtime `ExceptionGroup` activation pattern (`activeClauseOps clauses`),
    every dynamically executed handler observes unmodified `st0.ambient` with zero cross-clause leak. -/
theorem thm20_pep654_dynamic_subgroup_subsequence_soundness
    (st0 : ExecState23) (clauses : List Clause23)
    (hsync : ∀ cid k, st0.namedBank cid k = st0.ambient k)
    (hacc : v23AcceptsFrom [] (allClauseOps clauses) = true) :
    obsMatchesInit23 st0 st0 (activeClauseOps clauses) := by
  have hact : v23AcceptsFrom [] (activeClauseOps clauses) = true :=
    activeSubseq_accepts clauses [] hacc
  exact thm17_n_clause_trystar_noninterference st0 (activeClauseOps clauses) hsync hact

#print axioms thm01_sg12_walrus_receiver_leak_and_rejected
#print axioms thm02_sg13_inline_nested_container_subscript_leak_and_rejected
#print axioms thm03_sg14_functools_partial_callable_leak_and_rejected
#print axioms thm04_sg15_walrus_shared_copy_context_leak_and_rejected
#print axioms thm05_sg16_generator_yield_suspension_breaks_reset_and_rejected
#print axioms thm06_sg17a_finalbody_reads_handler_leak_and_rejected
#print axioms thm07_sg17b_nested_trystar_unhandled_reraise_leak_and_rejected
#print axioms thm08_pep654_split_partition_conservation
#print axioms thm09_pep654_multi_clause_unhandled_characterization
#print axioms thm10_zero_fp_ephemeral_copy_partial_accepted_and_safe
#print axioms thm11_zero_fp_sync_no_yield_try_finally_accepted_and_safe
#print axioms thm12_zero_fp_closing_guard_generator_accepted_and_safe
#print axioms thm13_zero_fp_per_clause_rebound_ctx_accepted_and_safe
#print axioms thm14_zero_fp_disjoint_slots_accepted_and_noninterfering
#print axioms thm15_single_op_channel_preservation
#print axioms thm16_inductive_prior_noninterference
#print axioms thm17_n_clause_trystar_noninterference
#print axioms thm18_trystar_with_finalbody_soundness
#print axioms thm19_nested_trystar_unhandled_reraise_soundness
#print axioms thm20_pep654_dynamic_subgroup_subsequence_soundness

end ProofGateTryStarV23
