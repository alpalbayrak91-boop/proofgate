/-!
SPDX-FileCopyrightText: 2026 AlpLab Research
SPDX-License-Identifier: MIT

ProofGateTryStarContextVarV2Soundness.lean
Operational semantics and soundness proof for PEP 654 `except*` ContextVar
isolation gate (PG-OCEMI-TRYSTAR-CTX-01 v2.1).
Pure-Init Lean 4.36.0 module (`set_option autoImplicit false`,
`set_option warningAsError true`, zero unproved obligations, zero custom axioms,
zero ASCII-36 characters).
-/

set_option autoImplicit false
set_option warningAsError true

namespace ProofGateTryStarV2

/-- ContextVar store mapping variable identifiers (Nat) to values (Nat). -/
abbrev Store := Nat → Nat

/-- Paired execution state tracking both the ambient store and a named Context copy `c`.
    Initially `c = copy_context()` satisfies `namedCtx = ambient`. -/
structure ExecState where
  ambient : Store
  namedCtx : Store

def update (s : Store) (k v : Nat) : Store :=
  fun x => if x = k then v else s x

/-- Handler actions in a PEP 654 `except*` clause covering v2.0 (D1..D4) and v2.1 (D5..D7). -/
inductive Action where
  | bareCopySet (k v : Nat)
  | ephemeralCopyRunSet (k v : Nat)
  | sharedCtxRunSet (k v : Nat)
  | freshNamedCtxRunSet (k v : Nat)
  | tryFinallyReset (k v : Nat)
  | nonFinallyReset (k v : Nat) (raises : Bool)
  | earlyExitFinallyReset (k v : Nat)
  | mutatedTokenOrRcvrFinally (k v : Nat)
  | lateCopyRunGet (k : Nat)
  | sharedCtxRunGet (k : Nat)
  | freshNamedCtxRunGet (k : Nat)
  | ambientGet (k : Nat)
  deriving Repr, DecidableEq

/-- Exact CPython 3.11+ PEP 567 / PEP 654 state transition for an `except*` handler. -/
def stepState (st : ExecState) : Action → ExecState
  | .bareCopySet k v               => { st with ambient := update st.ambient k v }
  | .ephemeralCopyRunSet _ _       => st
  | .sharedCtxRunSet k v           => { st with namedCtx := update st.namedCtx k v }
  | .freshNamedCtxRunSet k v       => { st with namedCtx := update st.ambient k v }
  | .tryFinallyReset _ _           => st
  | .nonFinallyReset k v true      => { st with ambient := update st.ambient k v }
  | .nonFinallyReset _ _ false     => st
  | .earlyExitFinallyReset k v     => { st with ambient := update st.ambient k v }
  | .mutatedTokenOrRcvrFinally k v => { st with ambient := update st.ambient k v }
  | .lateCopyRunGet _              => st
  | .sharedCtxRunGet _             => st
  | .freshNamedCtxRunGet _         => { st with namedCtx := st.ambient }
  | .ambientGet _                  => st

/-- Value observed by a read action in `st`. -/
def observeVal (st : ExecState) : Action → Option Nat
  | .lateCopyRunGet k      => some (st.ambient k)
  | .sharedCtxRunGet k     => some (st.namedCtx k)
  | .freshNamedCtxRunGet k => some (st.ambient k)
  | .ambientGet k          => some (st.ambient k)
  | _                      => none

/-- Static channel tag distinguishing ambient ContextVar slots from shared named Context slots. -/
inductive SlotTag where
  | amb (k : Nat)
  | named (k : Nat)
  deriving Repr, DecidableEq

/-- Static v2.1 gate: unrestored writes that escape a handler. -/
def escapingWrites : Action → List SlotTag
  | .bareCopySet k _               => [.amb k]
  | .ephemeralCopyRunSet _ _       => []
  | .sharedCtxRunSet k _           => [.named k]
  | .freshNamedCtxRunSet k _       => [.named k]
  | .tryFinallyReset _ _           => []
  | .nonFinallyReset k _ _         => [.amb k]
  | .earlyExitFinallyReset k _     => [.amb k]
  | .mutatedTokenOrRcvrFinally k _ => [.amb k]
  | .lateCopyRunGet _              => []
  | .sharedCtxRunGet _             => []
  | .freshNamedCtxRunGet _         => []
  | .ambientGet _                  => []

/-- Static v2.1 gate: slots read by a subsequent handler (respecting fresh `c = copy_context()` kills). -/
def incomingReads : Action → List SlotTag
  | .lateCopyRunGet k      => [.amb k]
  | .sharedCtxRunGet k     => [.named k]
  | .freshNamedCtxRunGet k => [.amb k]
  | .ambientGet k          => [.amb k]
  | _                      => []

/-- Two-clause static acceptance predicate (PG-OCEMI-TRYSTAR-CTX-01 v2.1). -/
def v21Accepts (h1 h2 : Action) : Prop :=
  ∀ tag, tag ∈ escapingWrites h1 → tag ∉ incomingReads h2

/-- T1 (D1a): Bare `copy_context()` before `cv.set(v)` leaks `v` into ambient `cv.get()`. -/
theorem thm01_d1a_bare_copy_context_leaks (st : ExecState) (k v : Nat) :
    observeVal (stepState st (.bareCopySet k v)) (.ambientGet k) = some v := by
  simp [stepState, observeVal, update]

/-- T2 (D1b): Late `copy_context().run(cv.get)` in handler 2 observes handler 1's ambient write. -/
theorem thm02_d1b_late_copy_run_sees_ambient_write (st : ExecState) (k v : Nat) :
    observeVal (stepState st (.bareCopySet k v)) (.lateCopyRunGet k) = some v := by
  simp [stepState, observeVal, update]

/-- T3 (0-FP Ephemeral CopyRun): Inline `copy_context().run(...)` preserves ambient state. -/
theorem thm03_ephemeral_copy_run_preserves_ambient (st : ExecState) (k v : Nat) :
    (stepState st (.ephemeralCopyRunSet k v)).ambient k = st.ambient k := by
  simp [stepState]

/-- T4 (0-FP TryFinally): Unconditional `try/finally: cv.reset(tok)` preserves ambient state. -/
theorem thm04_try_finally_reset_preserves_ambient (st : ExecState) (k v : Nat) :
    (stepState st (.tryFinallyReset k v)).ambient k = st.ambient k := by
  simp [stepState]

/-- T5 (D4b): Non-finally `reset(tok)` leaks `v` on the exception path (`raises = true`). -/
theorem thm05_d4b_non_finally_reset_leaks (st : ExecState) (k v : Nat) :
    observeVal (stepState st (.nonFinallyReset k v true)) (.ambientGet k) = some v := by
  simp [stepState, observeVal, update]

/-- T6 (D5): Early `return`/`raise` before `reset(tok)` inside `finally` leaks `v` and is rejected. -/
theorem thm06_d5_early_exit_finally_leaks_and_rejected (st : ExecState) (k v : Nat) :
    observeVal (stepState st (.earlyExitFinallyReset k v)) (.ambientGet k) = some v ∧
    ¬ v21Accepts (.earlyExitFinallyReset k v) (.ambientGet k) := by
  refine ⟨by simp [stepState, observeVal, update], ?_⟩
  intro hacc
  exact hacc (.amb k) (by simp [escapingWrites]) (by simp [incomingReads])

/-- T7 (D6): Reusing shared `c = copy_context()` across clauses leaks `v` via `namedCtx` and is rejected. -/
theorem thm07_d6_shared_ctx_across_clauses_leaks_and_rejected (st : ExecState) (k v : Nat) :
    observeVal (stepState st (.sharedCtxRunSet k v)) (.sharedCtxRunGet k) = some v ∧
    ¬ v21Accepts (.sharedCtxRunSet k v) (.sharedCtxRunGet k) := by
  refine ⟨by simp [stepState, observeVal, update], ?_⟩
  intro hacc
  exact hacc (.named k) (by simp [escapingWrites]) (by simp [incomingReads])

/-- T8 (0-FP Fresh Per-Clause Named Context): Rebinding `c = copy_context()` in handler 2 kills
    handler 1's `namedCtx` write and safely reads pre-handler ambient state. -/
theorem thm08_fresh_per_clause_named_ctx_accepted_and_safe (st : ExecState) (k v : Nat) :
    v21Accepts (.freshNamedCtxRunSet k v) (.freshNamedCtxRunGet k) ∧
    observeVal (stepState st (.freshNamedCtxRunSet k v)) (.freshNamedCtxRunGet k) = some (st.ambient k) := by
  refine ⟨?_, by simp [stepState, observeVal]⟩
  intro tag hmem hread
  simp [escapingWrites] at hmem
  subst hmem
  simp [incomingReads] at hread

/-- T9 (D7): Mutating or deleting `tok` or receiver before `finally: reset` leaks `v` and is rejected. -/
theorem thm09_d7_mutated_tok_or_rcvr_leaks_and_rejected (st : ExecState) (k v : Nat) :
    observeVal (stepState st (.mutatedTokenOrRcvrFinally k v)) (.ambientGet k) = some v ∧
    ¬ v21Accepts (.mutatedTokenOrRcvrFinally k v) (.ambientGet k) := by
  refine ⟨by simp [stepState, observeVal, update], ?_⟩
  intro hacc
  exact hacc (.amb k) (by simp [escapingWrites]) (by simp [incomingReads])

/-- T10 (Channel Frame Preservation): Under initial synchronization (`st.namedCtx k = st.ambient k`),
    any slot tag absent from `escapingWrites h1` preserves its exact initial value. -/
theorem thm10_channel_frame_preservation (st : ExecState) (h1 : Action) (k : Nat) :
    (SlotTag.amb k ∉ escapingWrites h1 → (stepState st h1).ambient k = st.ambient k) ∧
    (st.namedCtx k = st.ambient k → SlotTag.named k ∉ escapingWrites h1 →
      (stepState st h1).namedCtx k = st.namedCtx k) := by
  refine ⟨?_, ?_⟩
  · intro hamb
    cases h1 with
    | bareCopySet k' v =>
        simp [escapingWrites] at hamb
        simp [stepState, update, hamb]
    | ephemeralCopyRunSet _ _ => rfl
    | sharedCtxRunSet _ _ => rfl
    | freshNamedCtxRunSet _ _ => rfl
    | tryFinallyReset _ _ => rfl
    | nonFinallyReset k' v raises =>
        simp [escapingWrites] at hamb
        cases raises <;> simp [stepState, update, hamb]
    | earlyExitFinallyReset k' v =>
        simp [escapingWrites] at hamb
        simp [stepState, update, hamb]
    | mutatedTokenOrRcvrFinally k' v =>
        simp [escapingWrites] at hamb
        simp [stepState, update, hamb]
    | lateCopyRunGet _ => rfl
    | sharedCtxRunGet _ => rfl
    | freshNamedCtxRunGet _ => rfl
    | ambientGet _ => rfl
  · intro hsync hnamed
    cases h1 with
    | bareCopySet _ _ => rfl
    | ephemeralCopyRunSet _ _ => rfl
    | sharedCtxRunSet k' v =>
        simp [escapingWrites] at hnamed
        simp [stepState, update, hnamed]
    | freshNamedCtxRunSet k' v =>
        simp [escapingWrites] at hnamed
        simp [stepState, update, hnamed, hsync]
    | tryFinallyReset _ _ => rfl
    | nonFinallyReset _ _ raises =>
        cases raises <;> rfl
    | earlyExitFinallyReset _ _ => rfl
    | mutatedTokenOrRcvrFinally _ _ => rfl
    | lateCopyRunGet _ => rfl
    | sharedCtxRunGet _ => rfl
    | freshNamedCtxRunGet _ =>
        simp [stepState, hsync]
    | ambientGet _ => rfl

/-- T11 (Main v2.1 Soundness): For any synchronized pre-`try*` state (`st.namedCtx = st.ambient`),
    if PG-OCEMI-TRYSTAR-CTX-01 v2.1 accepts `(h1, h2)`, then every read in `h2` observes the exact
    pre-`try*` value from `st` (zero cross-clause ContextVar leak across both ambient and named Contexts). -/
theorem thm11_v21_gate_soundness (st : ExecState) (h1 h2 : Action)
    (hsync : ∀ x, st.namedCtx x = st.ambient x)
    (hacc : v21Accepts h1 h2) :
    observeVal (stepState st h1) h2 = observeVal st h2 := by
  cases h2 with
  | bareCopySet _ _ => rfl
  | ephemeralCopyRunSet _ _ => rfl
  | sharedCtxRunSet _ _ => rfl
  | freshNamedCtxRunSet _ _ => rfl
  | tryFinallyReset _ _ => rfl
  | nonFinallyReset _ _ _ => rfl
  | earlyExitFinallyReset _ _ => rfl
  | mutatedTokenOrRcvrFinally _ _ => rfl
  | lateCopyRunGet k =>
      have hk : SlotTag.amb k ∉ escapingWrites h1 := fun hm => hacc (.amb k) hm (by simp [incomingReads])
      have hpres := (thm10_channel_frame_preservation st h1 k).1 hk
      simp [observeVal, hpres]
  | sharedCtxRunGet k =>
      have hk : SlotTag.named k ∉ escapingWrites h1 := fun hm => hacc (.named k) hm (by simp [incomingReads])
      have hpres := (thm10_channel_frame_preservation st h1 k).2 (hsync k) hk
      simp [observeVal, hpres]
  | freshNamedCtxRunGet k =>
      have hk : SlotTag.amb k ∉ escapingWrites h1 := fun hm => hacc (.amb k) hm (by simp [incomingReads])
      have hpres := (thm10_channel_frame_preservation st h1 k).1 hk
      simp [observeVal, hpres]
  | ambientGet k =>
      have hk : SlotTag.amb k ∉ escapingWrites h1 := fun hm => hacc (.amb k) hm (by simp [incomingReads])
      have hpres := (thm10_channel_frame_preservation st h1 k).1 hk
      simp [observeVal, hpres]

#print axioms thm01_d1a_bare_copy_context_leaks
#print axioms thm02_d1b_late_copy_run_sees_ambient_write
#print axioms thm03_ephemeral_copy_run_preserves_ambient
#print axioms thm04_try_finally_reset_preserves_ambient
#print axioms thm05_d4b_non_finally_reset_leaks
#print axioms thm06_d5_early_exit_finally_leaks_and_rejected
#print axioms thm07_d6_shared_ctx_across_clauses_leaks_and_rejected
#print axioms thm08_fresh_per_clause_named_ctx_accepted_and_safe
#print axioms thm09_d7_mutated_tok_or_rcvr_leaks_and_rejected
#print axioms thm10_channel_frame_preservation
#print axioms thm11_v21_gate_soundness

end ProofGateTryStarV2
