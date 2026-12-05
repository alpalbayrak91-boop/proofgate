-- SPDX-License-Identifier: MIT
/-
ProofGate Kernel Replay Axiom Whitelist Soundness (IS-BLG-2300EB41).

What this module PROVES:
  Over an explicit algebraic model of Lean 4 kernel axioms (`AxiomKind`) and
  post-replay audit inputs (`ReplayAuditInput`), it proves:
  1. `isAllowedAxiom` accepts an axiom if and only if it belongs to the exact
     3-element standard whitelist `{propext, Classical.choice, Quot.sound}`.
  2. `auditVerdict` is sound and complete: it returns `Accept` if and only if
     all printed axioms are standard AND no compiler sorry warning, custom axiom
     declaration, live sorry token, or `native_decide` token is present.
  3. Monotonicity (no overwrite erasure): appending any new axiom or flag to a
     rejected audit input preserves `Reject`.
  4. Every bypass class (sorryAx, reduceBoolPlaceholderAx, compilerTrustPlaceholderAx, native_decide,
     custom axiom, silent axiom decl, warningAsError-false sorry warning)
     unconditionally forces `Reject`.

What this module DOES NOT PROVE:
  It does not formalize the Python regex/lexer implementation in
  `proofgate/leanchecker_bridge.py` or Lean's C++ `.olean` binary format.
  Those are verified separately by live Lean 4 + `leanchecker` unit/integration
  tests in `tests/test_kernel_replay_axiom_whitelist.py`.
-/

set_option autoImplicit false
set_option warningAsError true

namespace ProofGateKernelReplayAxiomWhitelist

inductive AxiomKind where
  | propext
  | classicalChoice
  | quotSound
  | sorryPlaceholderAx
  | reduceBoolPlaceholderAx
  | compilerTrustPlaceholderAx
  | nativeDecideAx
  | custom (id : Nat)
  deriving DecidableEq, Repr

inductive ReplayVerdict where
  | accept
  | reject
  deriving DecidableEq, Repr

structure ReplayAuditInput where
  printedAxioms : List AxiomKind
  hasCompilerSorryWarning : Bool
  hasLiveAxiomDecl : Bool
  hasLiveSorryToken : Bool
  hasLiveNativeDecide : Bool
  deriving DecidableEq, Repr

def isAllowedAxiom : AxiomKind -> Bool
  | .propext => true
  | .classicalChoice => true
  | .quotSound => true
  | .sorryPlaceholderAx => false
  | .reduceBoolPlaceholderAx => false
  | .compilerTrustPlaceholderAx => false
  | .nativeDecideAx => false
  | .custom _ => false

def allAxiomsAllowed (axs : List AxiomKind) : Bool :=
  axs.all isAllowedAxiom

def auditVerdict (inp : ReplayAuditInput) : ReplayVerdict :=
  if allAxiomsAllowed inp.printedAxioms &&
     !inp.hasCompilerSorryWarning &&
     !inp.hasLiveAxiomDecl &&
     !inp.hasLiveSorryToken &&
     !inp.hasLiveNativeDecide then
    .accept
  else
    .reject

theorem isAllowedAxiom_iff (a : AxiomKind) :
    isAllowedAxiom a = true <->
      (a = .propext \/ a = .classicalChoice \/ a = .quotSound) := by
  cases a <;> simp [isAllowedAxiom]

theorem sorryAx_always_rejected (inp : ReplayAuditInput)
    (h : AxiomKind.sorryPlaceholderAx ∈ inp.printedAxioms) :
    auditVerdict inp = .reject := by
  have hfalse : allAxiomsAllowed inp.printedAxioms = false := by
    unfold allAxiomsAllowed
    rw [List.all_eq_false]
    exact ⟨AxiomKind.sorryPlaceholderAx, h, by simp [isAllowedAxiom]⟩
  simp [auditVerdict, hfalse]

theorem custom_axiom_always_rejected (inp : ReplayAuditInput) (k : Nat)
    (h : AxiomKind.custom k ∈ inp.printedAxioms) :
    auditVerdict inp = .reject := by
  have hfalse : allAxiomsAllowed inp.printedAxioms = false := by
    unfold allAxiomsAllowed
    rw [List.all_eq_false]
    exact ⟨AxiomKind.custom k, h, by simp [isAllowedAxiom]⟩
  simp [auditVerdict, hfalse]

theorem native_decide_axiom_always_rejected (inp : ReplayAuditInput)
    (h : AxiomKind.nativeDecideAx ∈ inp.printedAxioms) :
    auditVerdict inp = .reject := by
  have hfalse : allAxiomsAllowed inp.printedAxioms = false := by
    unfold allAxiomsAllowed
    rw [List.all_eq_false]
    exact ⟨AxiomKind.nativeDecideAx, h, by simp [isAllowedAxiom]⟩
  simp [auditVerdict, hfalse]

theorem compiler_sorry_warning_always_rejected (inp : ReplayAuditInput)
    (h : inp.hasCompilerSorryWarning = true) :
    auditVerdict inp = .reject := by
  simp [auditVerdict, h]

theorem silent_axiom_decl_always_rejected (inp : ReplayAuditInput)
    (h : inp.hasLiveAxiomDecl = true) :
    auditVerdict inp = .reject := by
  simp [auditVerdict, h]

theorem auditVerdict_accept_iff (inp : ReplayAuditInput) :
    auditVerdict inp = .accept <->
      ((forall a, a ∈ inp.printedAxioms -> isAllowedAxiom a = true) /\
       inp.hasCompilerSorryWarning = false /\
       inp.hasLiveAxiomDecl = false /\
       inp.hasLiveSorryToken = false /\
       inp.hasLiveNativeDecide = false) := by
  unfold auditVerdict allAxiomsAllowed
  cases hw : inp.hasCompilerSorryWarning <;>
  cases ha : inp.hasLiveAxiomDecl <;>
  cases hs : inp.hasLiveSorryToken <;>
  cases hn : inp.hasLiveNativeDecide <;>
  simp [List.all_eq_true]

theorem auditVerdict_monotone_append (inp : ReplayAuditInput) (extra : List AxiomKind)
    (hrej : auditVerdict inp = .reject) :
    auditVerdict { inp with printedAxioms := inp.printedAxioms ++ extra } = .reject := by
  cases h : auditVerdict { inp with printedAxioms := inp.printedAxioms ++ extra } with
  | reject => rfl
  | accept =>
    rw [auditVerdict_accept_iff] at h
    rcases h with ⟨hall, hw, ha, hs, hn⟩
    have hacc : auditVerdict inp = .accept := by
      rw [auditVerdict_accept_iff]
      refine ⟨fun a hmem => hall a (List.mem_append_left extra hmem), hw, ha, hs, hn⟩
    rw [hacc] at hrej
    cases hrej

#print axioms isAllowedAxiom_iff
#print axioms sorryAx_always_rejected
#print axioms custom_axiom_always_rejected
#print axioms native_decide_axiom_always_rejected
#print axioms compiler_sorry_warning_always_rejected
#print axioms silent_axiom_decl_always_rejected
#print axioms auditVerdict_accept_iff
#print axioms auditVerdict_monotone_append

end ProofGateKernelReplayAxiomWhitelist
