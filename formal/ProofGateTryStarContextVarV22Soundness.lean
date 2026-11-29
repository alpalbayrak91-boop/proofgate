/-!
SPDX-FileCopyrightText: 2026 AlpLab Research
SPDX-License-Identifier: MIT

ProofGateTryStarContextVarV22Soundness.lean
Operational semantics, counterexample witnesses, TaskGroup `context=` isolation,
and N-clause inductive observational non-interference proof for PEP 654 `except*`
ContextVar isolation gate (PG-OCEMI-TRYSTAR-CTX-01 v2.2.0).
Pure-Init Lean 4.36.0 module (`set_option autoImplicit false`,
`set_option warningAsError true`, zero unproved obligations, zero custom axioms,
zero ASCII-36 characters).
-/

set_option autoImplicit false
set_option warningAsError true

namespace ProofGateTryStarV22

/-- Store mapping canonical ContextVar identifiers (`Nat`) to runtime values (`Nat`). -/
abbrev Store := Nat → Nat

/-- Synchronized execution state modeling CPython 3.11+ PEP 654 / PEP 567 / TaskGroup channels:
    `ambient` (active task context) and `namedCtx` (shared or parameter `Context` object). -/
structure ExecState22 where
  ambient  : Store
  namedCtx : Store

def updateStore (s : Store) (k v : Nat) : Store :=
  fun x => if x = k then v else s x

/-- Statements appearing in `finally:` before `var.reset(tok)` (D5, D8a, D8b). -/
inductive FinallyPrefix where
  | passStmt
  | constExpr
  | constNameAssign
  | assertStmt
  | subscriptOrAttrLoad
  | earlyControlOrCall
  deriving Repr, DecidableEq

/-- Fail-closed v2.2.0 `finally:` prefix guard (`_stmt_guaranteed_non_aborting`). -/
def isGuaranteedNonAborting : FinallyPrefix → Bool
  | .passStmt            => true
  | .constExpr           => true
  | .constNameAssign     => true
  | .assertStmt          => false
  | .subscriptOrAttrLoad => false
  | .earlyControlOrCall  => false

/-- Token and receiver integrity invariants required for `try ... finally: var.reset(tok)`
    (D7, D9 `import as`, D12 `box[0]=`/`h.var=`, SG-1/SG-2 `nonlocal` clobber, SG-3/SG-4 `pop`/`setattr`). -/
structure ResetGuard22 where
  tokUnmutated           : Bool
  noImportShadow         : Bool
  rcvrBaseUnmutated      : Bool
  noNestedNonlocalWrite  : Bool
  noContainerOrSetattrOp : Bool
  finallyPrefix          : FinallyPrefix
  deriving Repr, DecidableEq

/-- Exact condition under which `var.reset(tok)` restores the pre-handler ambient value on all paths. -/
def resetRestores (g : ResetGuard22) : Bool :=
  g.tokUnmutated &&
  g.noImportShadow &&
  g.rcvrBaseUnmutated &&
  g.noNestedNonlocalWrite &&
  g.noContainerOrSetattrOp &&
  isGuaranteedNonAborting g.finallyPrefix

/-- Dispatch forms capable of writing a ContextVar (D10a, D10b, SG-5, SG-6, SG-7). -/
inductive WriteDispatch where
  | directAttrSet
  | boundMethodAlias
  | getattrDynamicSet
  | walrusOrCondBoundSet
  | unboundDescriptorSet
  | methodcallerSet
  deriving Repr, DecidableEq

/-- Scheduling modes for `Context.run`, `asyncio.TaskGroup.create_task`, and `loop.call_soon` (SG-9, SG-10). -/
inductive ScheduleMode where
  | directAmbient
  | ephemeralCopyRun
  | taskDefaultCopy
  | taskExplicitFreshCopy
  | sharedNamedCtx
  | freshReboundNamedCtx
  deriving Repr, DecidableEq

/-- Canonical slot alias resolver unifying direct names, container slots (`box[0]`), and attributes (`h.var`) (SG-8). -/
inductive SlotExpr where
  | directVar (k : Nat)
  | containerElem (target : Nat)
  | holderAttr (target : Nat)
  deriving Repr, DecidableEq

def resolveCanonicalSlot : SlotExpr → Nat
  | .directVar k     => k
  | .containerElem k => k
  | .holderAttr k    => k

/-- Handler operations in an `except*` clause under CPython 3.11+ semantics. -/
inductive HandlerOp where
  | writeOp (mode : ScheduleMode) (disp : WriteDispatch) (slot : SlotExpr) (v : Nat)
  | guardedTryFinally (g : ResetGuard22) (slot : SlotExpr) (v : Nat)
  | rebindNamedCtxFromAmbient
  | readAmbient (slot : SlotExpr)
  | readTaskCopied (slot : SlotExpr)
  | readSharedNamedCtx (slot : SlotExpr)
  | readFreshReboundNamedCtx (slot : SlotExpr)
  deriving Repr, DecidableEq

/-- CPython 3.11+ operational state transition for a single `except*` handler operation. -/
def stepOp (st : ExecState22) : HandlerOp → ExecState22
  | .writeOp mode _ slot v =>
      let k := resolveCanonicalSlot slot
      match mode with
      | .directAmbient         => { st with ambient := updateStore st.ambient k v }
      | .ephemeralCopyRun      => st
      | .taskDefaultCopy       => st
      | .taskExplicitFreshCopy => st
      | .sharedNamedCtx        => { st with namedCtx := updateStore st.namedCtx k v }
      | .freshReboundNamedCtx  => { st with namedCtx := updateStore st.ambient k v }
  | .guardedTryFinally g slot v =>
      let k := resolveCanonicalSlot slot
      match resetRestores g with
      | true  => st
      | false => { st with ambient := updateStore st.ambient k v }
  | .rebindNamedCtxFromAmbient  => { st with namedCtx := st.ambient }
  | .readAmbient _              => st
  | .readTaskCopied _           => st
  | .readSharedNamedCtx _       => st
  | .readFreshReboundNamedCtx _ => { st with namedCtx := st.ambient }

/-- Value observed by a read handler operation in state `st`. -/
def observeOp (st : ExecState22) : HandlerOp → Option Nat
  | .readAmbient slot              => some (st.ambient (resolveCanonicalSlot slot))
  | .readTaskCopied slot           => some (st.ambient (resolveCanonicalSlot slot))
  | .readSharedNamedCtx slot       => some (st.namedCtx (resolveCanonicalSlot slot))
  | .readFreshReboundNamedCtx slot => some (st.ambient (resolveCanonicalSlot slot))
  | _                              => none

/-- Multi-handler sequential PEP 654 `except*` execution (`h_0, h_1, ..., h_{n-1}`). -/
def execHandlers : List HandlerOp → ExecState22 → ExecState22
  | [], st      => st
  | h :: hs, st => execHandlers hs (stepOp st h)

/-- Static channel tags tracked by PG-OCEMI-TRYSTAR-CTX-01 v2.2.0. -/
inductive ChannelTag where
  | amb (k : Nat)
  | named (k : Nat)
  deriving Repr, DecidableEq

/-- Static v2.2.0 escaping-write summary for a handler operation. -/
def escapingTags : HandlerOp → List ChannelTag
  | .writeOp mode _ slot _ =>
      let k := resolveCanonicalSlot slot
      match mode with
      | .directAmbient         => [.amb k]
      | .ephemeralCopyRun      => []
      | .taskDefaultCopy       => []
      | .taskExplicitFreshCopy => []
      | .sharedNamedCtx        => [.named k]
      | .freshReboundNamedCtx  => [.named k]
  | .guardedTryFinally g slot _ =>
      let k := resolveCanonicalSlot slot
      match resetRestores g with
      | true  => []
      | false => [.amb k]
  | .rebindNamedCtxFromAmbient  => []
  | .readAmbient _              => []
  | .readTaskCopied _           => []
  | .readSharedNamedCtx _       => []
  | .readFreshReboundNamedCtx _ => []

/-- Static v2.2.0 incoming-read summary (`readSharedNamedCtx` tracks both `.amb k` and `.named k`
    matching line 283 of `trystar_contextvar_gate.py` so 3-clause ambient->copy->run chains are caught). -/
def readTags : HandlerOp → List ChannelTag
  | .readAmbient slot              => [.amb (resolveCanonicalSlot slot)]
  | .readTaskCopied slot           => [.amb (resolveCanonicalSlot slot)]
  | .readSharedNamedCtx slot       => [.amb (resolveCanonicalSlot slot), .named (resolveCanonicalSlot slot)]
  | .readFreshReboundNamedCtx slot => [.amb (resolveCanonicalSlot slot)]
  | _                              => []

/-- Pairwise static acceptance predicate (v2.2.0). -/
def v22AcceptsPair (h1 h2 : HandlerOp) : Prop :=
  ∀ tag, tag ∈ escapingTags h1 → tag ∉ readTags h2

/-- Inductive N-clause acceptance with rolling `prior_unrestored` set (`prior`). -/
def v22AcceptsWithPrior : List ChannelTag → List HandlerOp → Prop
  | _, [] => True
  | prior, h :: hs =>
      (∀ tag, tag ∈ prior → tag ∉ readTags h) ∧
      v22AcceptsWithPrior (prior ++ escapingTags h) hs

def v22AcceptsList (hs : List HandlerOp) : Prop :=
  v22AcceptsWithPrior [] hs

/-- True when every handler executed in sequence observes the exact pre-`try*` value from `st0`. -/
def allReadsMatchInitial (st0 : ExecState22) : ExecState22 → List HandlerOp → Prop
  | _, [] => True
  | st, h :: hs =>
      observeOp st h = observeOp st0 h ∧
      allReadsMatchInitial st0 (stepOp st h) hs

/-- T1 (D8a): `assert False` before `reset(tok)` in `finally:` aborts restoration, leaks `v`, and is rejected. -/
theorem thm01_d8a_assert_in_finally_leaks_and_rejected (st : ExecState22) (k v : Nat) :
    let g : ResetGuard22 := ⟨true, true, true, true, true, .assertStmt⟩
    observeOp (stepOp st (.guardedTryFinally g (.directVar k) v)) (.readAmbient (.directVar k)) = some v ∧
    ¬ v22AcceptsPair (.guardedTryFinally g (.directVar k) v) (.readAmbient (.directVar k)) := by
  refine ⟨by simp [stepOp, observeOp, resetRestores, isGuaranteedNonAborting, resolveCanonicalSlot, updateStore], ?_⟩
  intro hacc
  exact hacc (.amb k) (List.Mem.head _) (List.Mem.head _)

/-- T2 (D8b): Subscript/attribute exception (`[][0]`) in `finally:` leaks `v` and is rejected by fail-closed guard. -/
theorem thm02_d8b_subscript_abort_in_finally_leaks_and_rejected (st : ExecState22) (k v : Nat) :
    let g : ResetGuard22 := ⟨true, true, true, true, true, .subscriptOrAttrLoad⟩
    observeOp (stepOp st (.guardedTryFinally g (.directVar k) v)) (.readAmbient (.directVar k)) = some v ∧
    ¬ v22AcceptsPair (.guardedTryFinally g (.directVar k) v) (.readAmbient (.directVar k)) := by
  refine ⟨by simp [stepOp, observeOp, resetRestores, isGuaranteedNonAborting, resolveCanonicalSlot, updateStore], ?_⟩
  intro hacc
  exact hacc (.amb k) (List.Mem.head _) (List.Mem.head _)

/-- T3 (D9): `import math as tok` inside `try:` shadows token, leaks `v`, and is rejected. -/
theorem thm03_d9_import_shadow_tok_leaks_and_rejected (st : ExecState22) (p : FinallyPrefix) (k v : Nat) :
    let g : ResetGuard22 := ⟨true, false, true, true, true, p⟩
    observeOp (stepOp st (.guardedTryFinally g (.directVar k) v)) (.readAmbient (.directVar k)) = some v ∧
    ¬ v22AcceptsPair (.guardedTryFinally g (.directVar k) v) (.readAmbient (.directVar k)) := by
  refine ⟨by simp [stepOp, observeOp, resetRestores, resolveCanonicalSlot, updateStore], ?_⟩
  intro hacc
  exact hacc (.amb k) (List.Mem.head _) (List.Mem.head _)

/-- T4 (D10a/b + SG-5 + SG-7): Every ambient write dispatch form (`setter`, `getattr`, walrus, `ContextVar.set`, `methodcaller`)
    is uniformly captured and rejected when read by a later clause. -/
theorem thm04_d10_sg5_sg7_all_ambient_write_dispatches_caught
    (st : ExecState22) (d : WriteDispatch) (k v : Nat) :
    observeOp (stepOp st (.writeOp .directAmbient d (.directVar k) v)) (.readAmbient (.directVar k)) = some v ∧
    ¬ v22AcceptsPair (.writeOp .directAmbient d (.directVar k) v) (.readAmbient (.directVar k)) := by
  refine ⟨by simp [stepOp, observeOp, resolveCanonicalSlot, updateStore], ?_⟩
  intro hacc
  exact hacc (.amb k) (List.Mem.head _) (List.Mem.head _)

/-- T5 (D12a/b): Mutating container/attribute receiver (`box[0] = OTHER`, `h.var = OTHER`) breaks reset and is rejected. -/
theorem thm05_d12_receiver_base_mutation_leaks_and_rejected (st : ExecState22) (p : FinallyPrefix) (k v : Nat) :
    let g : ResetGuard22 := ⟨true, true, false, true, true, p⟩
    observeOp (stepOp st (.guardedTryFinally g (.containerElem k) v)) (.readAmbient (.directVar k)) = some v ∧
    ¬ v22AcceptsPair (.guardedTryFinally g (.containerElem k) v) (.readAmbient (.directVar k)) := by
  refine ⟨by simp [stepOp, observeOp, resetRestores, resolveCanonicalSlot, updateStore], ?_⟩
  intro hacc
  exact hacc (.amb k) (List.Mem.head _) (List.Mem.head _)

/-- T6 (SG-1 / SG-2): Nested `if True: def f(): nonlocal tok` and pre-`try` closure clobber calls leak `v` and are rejected. -/
theorem thm06_sg1_sg2_nested_or_helper_nonlocal_clobber_rejected
    (st : ExecState22) (p : FinallyPrefix) (k v : Nat) :
    let g : ResetGuard22 := ⟨true, true, true, false, true, p⟩
    observeOp (stepOp st (.guardedTryFinally g (.directVar k) v)) (.readAmbient (.directVar k)) = some v ∧
    ¬ v22AcceptsPair (.guardedTryFinally g (.directVar k) v) (.readAmbient (.directVar k)) := by
  refine ⟨by simp [stepOp, observeOp, resetRestores, resolveCanonicalSlot, updateStore], ?_⟩
  intro hacc
  exact hacc (.amb k) (List.Mem.head _) (List.Mem.head _)

/-- T7 (SG-3 / SG-4): In-place `box.pop()` / `setattr(h, 'var', OTHER)` inside `try:` leaks `v` and is rejected. -/
theorem thm07_sg3_sg4_container_mutator_or_setattr_rejected
    (st : ExecState22) (p : FinallyPrefix) (k v : Nat) :
    let g : ResetGuard22 := ⟨true, true, true, true, false, p⟩
    observeOp (stepOp st (.guardedTryFinally g (.holderAttr k) v)) (.readAmbient (.directVar k)) = some v ∧
    ¬ v22AcceptsPair (.guardedTryFinally g (.holderAttr k) v) (.readAmbient (.directVar k)) := by
  refine ⟨by simp [stepOp, observeOp, resetRestores, resolveCanonicalSlot, updateStore], ?_⟩
  intro hacc
  exact hacc (.amb k) (List.Mem.head _) (List.Mem.head _)

/-- T8 (SG-8): Static container/attribute alias resolution unifies `box[0].set(v)` with `ROLE.get()` (closing TD-1). -/
theorem thm08_sg8_container_alias_unifies_with_direct_var
    (st : ExecState22) (d : WriteDispatch) (k v : Nat) :
    observeOp (stepOp st (.writeOp .directAmbient d (.containerElem k) v)) (.readAmbient (.directVar k)) = some v ∧
    ¬ v22AcceptsPair (.writeOp .directAmbient d (.containerElem k) v) (.readAmbient (.directVar k)) := by
  refine ⟨by simp [stepOp, observeOp, resolveCanonicalSlot, updateStore], ?_⟩
  intro hacc
  exact hacc (.amb k) (List.Mem.head _) (List.Mem.head _)

/-- T9 (SG-6 / SG-9 / SG-10): Shared `Context` across `c.run(setter, ...)`, `TaskGroup.create_task(..., context=c)`,
    `loop.call_soon(..., context=c)`, or parameter `shared_ctx.run(...)` leaks via `namedCtx` and is rejected. -/
theorem thm09_sg6_sg9_sg10_shared_named_ctx_schedule_rejected
    (st : ExecState22) (d : WriteDispatch) (k v : Nat) :
    observeOp (stepOp st (.writeOp .sharedNamedCtx d (.directVar k) v)) (.readSharedNamedCtx (.directVar k)) = some v ∧
    ¬ v22AcceptsPair (.writeOp .sharedNamedCtx d (.directVar k) v) (.readSharedNamedCtx (.directVar k)) := by
  refine ⟨by simp [stepOp, observeOp, resolveCanonicalSlot, updateStore], ?_⟩
  intro hacc
  exact hacc (.named k) (List.Mem.head _) (List.Mem.tail _ (List.Mem.head _))

/-- T10 (SG-11 3-Clause Ambient-to-Named Relay): Ambient write in H1, `c = copy_context()` in H2,
    and `c.run(ROLE.get)` in H3 leaks `v` and is rejected by `v22AcceptsList`. -/
theorem thm10_sg11_three_clause_ambient_to_named_relay_rejected
    (st : ExecState22) (d : WriteDispatch) (k v : Nat) :
    let h1 := HandlerOp.writeOp .directAmbient d (.directVar k) v
    let h2 := HandlerOp.rebindNamedCtxFromAmbient
    let h3 := HandlerOp.readSharedNamedCtx (.directVar k)
    observeOp (stepOp (stepOp st h1) h2) h3 = some v ∧
    ¬ v22AcceptsList [h1, h2, h3] := by
  refine ⟨by simp [stepOp, observeOp, resolveCanonicalSlot, updateStore], ?_⟩
  intro hacc
  rcases hacc with ⟨_, _, h3_disj, _⟩
  exact h3_disj (.amb k) (List.Mem.head _) (List.Mem.head _)

/-- T11 (0-FP TaskGroup Default Context): `tg.create_task(h0())` (default `context=None`) isolates child writes
    and is accepted when paired with `tg.create_task(h1())` (eliminating v2.1.0 false positive). -/
theorem thm11_zero_fp_taskgroup_default_copy_accepted_and_safe
    (st : ExecState22) (d : WriteDispatch) (k v : Nat) :
    v22AcceptsPair (.writeOp .taskDefaultCopy d (.directVar k) v) (.readTaskCopied (.directVar k)) ∧
    observeOp (stepOp st (.writeOp .taskDefaultCopy d (.directVar k) v)) (.readTaskCopied (.directVar k)) =
      some (st.ambient k) := by
  refine ⟨?_, rfl⟩
  intro _ hmem
  cases hmem

/-- T12 (0-FP TaskGroup Explicit Fresh `copy_context()`): `tg.create_task(h0(), context=copy_context())`
    is accepted and preserves parent ambient state. -/
theorem thm12_zero_fp_taskgroup_explicit_fresh_copy_accepted_and_safe
    (st : ExecState22) (d : WriteDispatch) (k v : Nat) :
    v22AcceptsPair (.writeOp .taskExplicitFreshCopy d (.directVar k) v) (.readTaskCopied (.directVar k)) ∧
    observeOp (stepOp st (.writeOp .taskExplicitFreshCopy d (.directVar k) v)) (.readTaskCopied (.directVar k)) =
      some (st.ambient k) := by
  refine ⟨?_, rfl⟩
  intro _ hmem
  cases hmem

/-- T13 (D1b for TaskGroup): Ambient write in Handler 1 followed by `tg.create_task(read)` in Handler 2
    snapshots dirty ambient `v` and is soundly rejected. -/
theorem thm13_ambient_write_into_taskgroup_copy_rejected
    (st : ExecState22) (d : WriteDispatch) (k v : Nat) :
    observeOp (stepOp st (.writeOp .directAmbient d (.directVar k) v)) (.readTaskCopied (.directVar k)) = some v ∧
    ¬ v22AcceptsPair (.writeOp .directAmbient d (.directVar k) v) (.readTaskCopied (.directVar k)) := by
  refine ⟨by simp [stepOp, observeOp, resolveCanonicalSlot, updateStore], ?_⟩
  intro hacc
  exact hacc (.amb k) (List.Mem.head _) (List.Mem.head _)

/-- T14 (0-FP Valid Guarded `try/finally` Reset): When all 5 integrity guards and safe `finally:` prefix hold,
    `guardedTryFinally` is accepted and preserves ambient state. -/
theorem thm14_zero_fp_valid_try_finally_accepted_and_safe (st : ExecState22) (k v : Nat) :
    let g : ResetGuard22 := ⟨true, true, true, true, true, .passStmt⟩
    v22AcceptsPair (.guardedTryFinally g (.directVar k) v) (.readAmbient (.directVar k)) ∧
    observeOp (stepOp st (.guardedTryFinally g (.directVar k) v)) (.readAmbient (.directVar k)) =
      some (st.ambient k) := by
  refine ⟨?_, rfl⟩
  intro _ hmem
  cases hmem

/-- T15 (0-FP Fresh Rebound Named `c = copy_context()`): Rebinding `c = copy_context()` per clause kills
    the previous clause's `namedCtx` mutation and reads clean pre-`try*` ambient state. -/
theorem thm15_zero_fp_fresh_rebound_named_ctx_accepted_and_safe
    (st : ExecState22) (d : WriteDispatch) (k v : Nat) :
    v22AcceptsPair (.writeOp .freshReboundNamedCtx d (.directVar k) v) (.readFreshReboundNamedCtx (.directVar k)) ∧
    observeOp (stepOp st (.writeOp .freshReboundNamedCtx d (.directVar k) v)) (.readFreshReboundNamedCtx (.directVar k)) =
      some (st.ambient k) := by
  refine ⟨?_, rfl⟩
  intro tag hmem hread
  cases hmem with
  | head =>
      cases hread with
      | tail _ htl => cases htl
  | tail _ htl => cases htl

/-- T16 (Single-Step 2-Channel Frame Preservation): Any channel tag outside `escapingTags op` preserves
    the synchronized pre-`try*` invariant `(st.ambient k = st0.ambient k, st.namedCtx k = st0.ambient k)`. -/
theorem thm16_single_step_channel_preservation
    (st0 st : ExecState22) (op : HandlerOp) (k : Nat) :
    (st.ambient k = st0.ambient k →
      ChannelTag.amb k ∉ escapingTags op →
      (stepOp st op).ambient k = st0.ambient k) ∧
    (st.ambient k = st0.ambient k →
      st.namedCtx k = st0.ambient k →
      ChannelTag.named k ∉ escapingTags op →
      (stepOp st op).namedCtx k = st0.ambient k) := by
  refine ⟨?_, ?_⟩
  · intro hamb hnot
    cases op with
    | writeOp mode disp slot v =>
        cases mode with
        | directAmbient =>
            have hne : k ≠ resolveCanonicalSlot slot := fun heq =>
              hnot (heq ▸ List.Mem.head _)
            simp [stepOp, updateStore, hne, hamb]
        | ephemeralCopyRun => exact hamb
        | taskDefaultCopy => exact hamb
        | taskExplicitFreshCopy => exact hamb
        | sharedNamedCtx => exact hamb
        | freshReboundNamedCtx => exact hamb
    | guardedTryFinally g slot v =>
        cases hres : resetRestores g
        · have hne : k ≠ resolveCanonicalSlot slot := fun heq => by
            apply hnot
            simp [escapingTags, hres, heq]
          simp [stepOp, hres, updateStore, hne, hamb]
        · simp [stepOp, hres, hamb]
    | rebindNamedCtxFromAmbient => exact hamb
    | readAmbient _ => exact hamb
    | readTaskCopied _ => exact hamb
    | readSharedNamedCtx _ => exact hamb
    | readFreshReboundNamedCtx _ => exact hamb
  · intro hamb hnamed hnot
    cases op with
    | writeOp mode disp slot v =>
        cases mode with
        | directAmbient => exact hnamed
        | ephemeralCopyRun => exact hnamed
        | taskDefaultCopy => exact hnamed
        | taskExplicitFreshCopy => exact hnamed
        | sharedNamedCtx =>
            have hne : k ≠ resolveCanonicalSlot slot := fun heq =>
              hnot (heq ▸ List.Mem.head _)
            simp [stepOp, updateStore, hne, hnamed]
        | freshReboundNamedCtx =>
            have hne : k ≠ resolveCanonicalSlot slot := fun heq =>
              hnot (heq ▸ List.Mem.head _)
            simp [stepOp, updateStore, hne, hamb]
    | guardedTryFinally g slot v =>
        cases hres : resetRestores g <;> simp [stepOp, hres, hnamed]
    | rebindNamedCtxFromAmbient =>
        simp [stepOp, hamb]
    | readAmbient _ => exact hnamed
    | readTaskCopied _ => exact hnamed
    | readSharedNamedCtx _ => exact hnamed
    | readFreshReboundNamedCtx _ =>
        simp [stepOp, hamb]

/-- T17 (Inductive Multi-Clause Frame & Read Non-Interference Lemma): Under the rolling `prior` invariant,
    every accepted suffix `hs` observes exact initial values from `st0`. -/
theorem thm17_inductive_prior_noninterference
    (st0 : ExecState22)
    (hsync : ∀ k, st0.namedCtx k = st0.ambient k)
    (hs : List HandlerOp) :
    ∀ (st : ExecState22) (prior : List ChannelTag),
      (∀ k, ChannelTag.amb k ∉ prior → st.ambient k = st0.ambient k) →
      (∀ k, ChannelTag.amb k ∉ prior → ChannelTag.named k ∉ prior → st.namedCtx k = st0.ambient k) →
      v22AcceptsWithPrior prior hs →
      allReadsMatchInitial st0 st hs := by
  induction hs with
  | nil =>
      intro _ _ _ _ _
      trivial
  | cons h rest ih =>
      intro st prior hamb_inv hnam_inv hacc
      rcases hacc with ⟨hdisj, hrest_acc⟩
      refine ⟨?_, ?_⟩
      · cases h with
        | writeOp _ _ _ _ => rfl
        | guardedTryFinally _ _ _ => rfl
        | rebindNamedCtxFromAmbient => rfl
        | readAmbient slot =>
            have hk : ChannelTag.amb (resolveCanonicalSlot slot) ∉ prior :=
              fun hm => hdisj (.amb (resolveCanonicalSlot slot)) hm (List.Mem.head _)
            simp [observeOp, hamb_inv (resolveCanonicalSlot slot) hk]
        | readTaskCopied slot =>
            have hk : ChannelTag.amb (resolveCanonicalSlot slot) ∉ prior :=
              fun hm => hdisj (.amb (resolveCanonicalSlot slot)) hm (List.Mem.head _)
            simp [observeOp, hamb_inv (resolveCanonicalSlot slot) hk]
        | readSharedNamedCtx slot =>
            have hk_amb : ChannelTag.amb (resolveCanonicalSlot slot) ∉ prior :=
              fun hm => hdisj (.amb (resolveCanonicalSlot slot)) hm (List.Mem.head _)
            have hk_nam : ChannelTag.named (resolveCanonicalSlot slot) ∉ prior :=
              fun hm => hdisj (.named (resolveCanonicalSlot slot)) hm (List.Mem.tail _ (List.Mem.head _))
            have hcur := hnam_inv (resolveCanonicalSlot slot) hk_amb hk_nam
            simp [observeOp, hcur, hsync (resolveCanonicalSlot slot)]
        | readFreshReboundNamedCtx slot =>
            have hk : ChannelTag.amb (resolveCanonicalSlot slot) ∉ prior :=
              fun hm => hdisj (.amb (resolveCanonicalSlot slot)) hm (List.Mem.head _)
            simp [observeOp, hamb_inv (resolveCanonicalSlot slot) hk]
      · apply ih (stepOp st h) (prior ++ escapingTags h)
        · intro k hk_app
          have hk_p : ChannelTag.amb k ∉ prior := fun hm => hk_app (List.mem_append_left _ hm)
          have hk_e : ChannelTag.amb k ∉ escapingTags h := fun hm => hk_app (List.mem_append_right _ hm)
          exact (thm16_single_step_channel_preservation st0 st h k).1 (hamb_inv k hk_p) hk_e
        · intro k hk_amb_app hk_nam_app
          have hk_amb_p : ChannelTag.amb k ∉ prior := fun hm => hk_amb_app (List.mem_append_left _ hm)
          have hk_nam_p : ChannelTag.named k ∉ prior := fun hm => hk_nam_app (List.mem_append_left _ hm)
          have hk_nam_e : ChannelTag.named k ∉ escapingTags h := fun hm => hk_nam_app (List.mem_append_right _ hm)
          exact (thm16_single_step_channel_preservation st0 st h k).2
            (hamb_inv k hk_amb_p)
            (hnam_inv k hk_amb_p hk_nam_p)
            hk_nam_e
        · exact hrest_acc

/-- T18 (Main N-Clause End-to-End Soundness Theorem for PG-OCEMI-TRYSTAR-CTX-01 v2.2.0):
    For any synchronized pre-`try*` state `st0` (`st0.namedCtx = st0.ambient`) and ANY sequence `hs`
    of `except*` handlers of arbitrary length `N` accepted by `v22AcceptsList hs`, every handler in `hs`
    observes the exact pre-`try*` ContextVar state (zero cross-clause leak across ambient, named Context,
    and TaskGroup execution channels). -/
theorem thm18_v22_n_clause_noninterference_soundness
    (st0 : ExecState22) (hs : List HandlerOp)
    (hsync : ∀ k, st0.namedCtx k = st0.ambient k)
    (hacc : v22AcceptsList hs) :
    allReadsMatchInitial st0 st0 hs := by
  apply thm17_inductive_prior_noninterference st0 hsync hs st0 []
  · intro _ _
    rfl
  · intro k _ _
    exact hsync k
  · exact hacc

#print axioms thm01_d8a_assert_in_finally_leaks_and_rejected
#print axioms thm02_d8b_subscript_abort_in_finally_leaks_and_rejected
#print axioms thm03_d9_import_shadow_tok_leaks_and_rejected
#print axioms thm04_d10_sg5_sg7_all_ambient_write_dispatches_caught
#print axioms thm05_d12_receiver_base_mutation_leaks_and_rejected
#print axioms thm06_sg1_sg2_nested_or_helper_nonlocal_clobber_rejected
#print axioms thm07_sg3_sg4_container_mutator_or_setattr_rejected
#print axioms thm08_sg8_container_alias_unifies_with_direct_var
#print axioms thm09_sg6_sg9_sg10_shared_named_ctx_schedule_rejected
#print axioms thm10_sg11_three_clause_ambient_to_named_relay_rejected
#print axioms thm11_zero_fp_taskgroup_default_copy_accepted_and_safe
#print axioms thm12_zero_fp_taskgroup_explicit_fresh_copy_accepted_and_safe
#print axioms thm13_ambient_write_into_taskgroup_copy_rejected
#print axioms thm14_zero_fp_valid_try_finally_accepted_and_safe
#print axioms thm15_zero_fp_fresh_rebound_named_ctx_accepted_and_safe
#print axioms thm16_single_step_channel_preservation
#print axioms thm17_inductive_prior_noninterference
#print axioms thm18_v22_n_clause_noninterference_soundness

end ProofGateTryStarV22
