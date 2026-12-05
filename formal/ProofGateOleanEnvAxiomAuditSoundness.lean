/-!
# ProofGate Compiled .olean Environment Axiom Audit Soundness

## What this file proves
Over an abstract finite module environment `ModuleAudit` (a list of compiled
constants with `isAxiomDecl : Bool` and transitive axiom sets `axioms : List AxKind`),
together with an external auditor process outcome (`rc : Nat`, `sawOkSentinel : Bool`),
this file universally proves:
1. Soundness: if `decideOleanAudit` returns `.accept`, then the auditor exited 0,
   emitted the `PG_AXIOM_AUDIT_OK` sentinel, no constant in the module is an axiom
   declaration, and every transitive axiom of every constant belongs to the standard
   3-axiom whitelist `{propext, Classical.choice, Quot.sound}`.
2. Completeness against escape classes: any module containing a `sorryPlaceholder`,
   `kernelTrust`, or `custom` transitive axiom, or any `isAxiomDecl = true` constant
   (regardless of surface syntax, macro expansion, char-quote desync, or `warn.sorry`),
   is strictly rejected.
3. Fail-closed process/sentinel soundness: any non-zero exit code or missing OK
   sentinel is strictly rejected.
4. Zero false positives: a clean module with `rc = 0`, `sawOkSentinel = true`,
   no custom axiom declarations, and only standard transitive axioms is accepted.

## What this file does NOT prove
This file does not formalize Lean 4's C++ `.olean` binary deserializer, OS subprocess
execution, or Python string parsing; those are tested empirically in
`tests/test_olean_env_axiom_audit.py`.
-/

namespace ProofGateOleanEnvAxiomAudit

inductive AxKind where
  | propext
  | classicalChoice
  | quotSound
  | sorryPlaceholder
  | kernelTrust
  | custom
  deriving DecidableEq, Repr

def isStandardAx : AxKind -> Bool
  | .propext => true
  | .classicalChoice => true
  | .quotSound => true
  | .sorryPlaceholder => false
  | .kernelTrust => false
  | .custom => false

structure ConstEntry where
  isAxiomDecl : Bool
  transitiveAxioms : List AxKind

inductive AuditVerdict where
  | accept
  | reject
  deriving DecidableEq, Repr

def constClean (c : ConstEntry) : Bool :=
  (!c.isAxiomDecl) && c.transitiveAxioms.all isStandardAx

def moduleClean (consts : List ConstEntry) : Bool :=
  consts.all constClean

def decideOleanAudit (rc : Nat) (sawOkSentinel : Bool) (consts : List ConstEntry) : AuditVerdict :=
  if rc == 0 && sawOkSentinel && moduleClean consts then
    .accept
  else
    .reject

theorem olean_audit_accept_implies_no_custom_axiom_decl
    (rc : Nat) (sawOk : Bool) (consts : List ConstEntry)
    (hAcc : decideOleanAudit rc sawOk consts = .accept)
    (c : ConstEntry) (hc : c ∈ consts) :
    c.isAxiomDecl = false := by
  unfold decideOleanAudit at hAcc
  split at hAcc
  · rename_i hCond
    have hMod : moduleClean consts = true := (Bool.and_eq_true _ _).mp hCond |>.2
    have hC : constClean c = true := List.all_eq_true.mp hMod c hc
    have hNot : (!c.isAxiomDecl) = true := (Bool.and_eq_true _ _).mp hC |>.1
    cases hFlag : c.isAxiomDecl
    · rfl
    · rw [hFlag] at hNot; cases hNot
  · cases hAcc

theorem olean_audit_accept_implies_standard_axioms_only
    (rc : Nat) (sawOk : Bool) (consts : List ConstEntry)
    (hAcc : decideOleanAudit rc sawOk consts = .accept)
    (c : ConstEntry) (hc : c ∈ consts)
    (ax : AxKind) (hax : ax ∈ c.transitiveAxioms) :
    isStandardAx ax = true := by
  unfold decideOleanAudit at hAcc
  split at hAcc
  · rename_i hCond
    have hMod : moduleClean consts = true := (Bool.and_eq_true _ _).mp hCond |>.2
    have hC : constClean c = true := List.all_eq_true.mp hMod c hc
    have hAll : c.transitiveAxioms.all isStandardAx = true := (Bool.and_eq_true _ _).mp hC |>.2
    exact List.all_eq_true.mp hAll ax hax
  · cases hAcc

theorem sorryAx_transitive_always_rejected
    (rc : Nat) (sawOk : Bool) (consts : List ConstEntry)
    (c : ConstEntry) (hc : c ∈ consts)
    (hSorry : AxKind.sorryPlaceholder ∈ c.transitiveAxioms) :
    decideOleanAudit rc sawOk consts = .reject := by
  cases hV : decideOleanAudit rc sawOk consts
  · exfalso
    have hStd := olean_audit_accept_implies_standard_axioms_only rc sawOk consts hV c hc .sorryPlaceholder hSorry
    cases hStd
  · rfl

theorem kernel_trust_transitive_always_rejected
    (rc : Nat) (sawOk : Bool) (consts : List ConstEntry)
    (c : ConstEntry) (hc : c ∈ consts)
    (hTrust : AxKind.kernelTrust ∈ c.transitiveAxioms) :
    decideOleanAudit rc sawOk consts = .reject := by
  cases hV : decideOleanAudit rc sawOk consts
  · exfalso
    have hStd := olean_audit_accept_implies_standard_axioms_only rc sawOk consts hV c hc .kernelTrust hTrust
    cases hStd
  · rfl

theorem custom_axiom_transitive_always_rejected
    (rc : Nat) (sawOk : Bool) (consts : List ConstEntry)
    (c : ConstEntry) (hc : c ∈ consts)
    (hCust : AxKind.custom ∈ c.transitiveAxioms) :
    decideOleanAudit rc sawOk consts = .reject := by
  cases hV : decideOleanAudit rc sawOk consts
  · exfalso
    have hStd := olean_audit_accept_implies_standard_axioms_only rc sawOk consts hV c hc .custom hCust
    cases hStd
  · rfl

theorem macro_or_attr_axiom_decl_always_rejected
    (rc : Nat) (sawOk : Bool) (consts : List ConstEntry)
    (c : ConstEntry) (hc : c ∈ consts)
    (hDecl : c.isAxiomDecl = true) :
    decideOleanAudit rc sawOk consts = .reject := by
  cases hV : decideOleanAudit rc sawOk consts
  · exfalso
    have hFalse := olean_audit_accept_implies_no_custom_axiom_decl rc sawOk consts hV c hc
    rw [hDecl] at hFalse
    cases hFalse
  · rfl

theorem missing_ok_sentinel_always_rejected
    (rc : Nat) (consts : List ConstEntry) :
    decideOleanAudit rc false consts = .reject := by
  unfold decideOleanAudit
  simp

theorem nonzero_audit_rc_always_rejected
    (rc : Nat) (hNz : rc ≠ 0) (sawOk : Bool) (consts : List ConstEntry) :
    decideOleanAudit rc sawOk consts = .reject := by
  unfold decideOleanAudit
  have hBeq : (rc == 0) = false := beq_false_of_ne hNz
  simp [hBeq]

theorem clean_standard_module_accepted
    (consts : List ConstEntry)
    (hNoDecl : ∀ c ∈ consts, c.isAxiomDecl = false)
    (hStd : ∀ c ∈ consts, ∀ ax ∈ c.transitiveAxioms, isStandardAx ax = true) :
    decideOleanAudit 0 true consts = .accept := by
  unfold decideOleanAudit
  have hMod : moduleClean consts = true := by
    unfold moduleClean
    apply List.all_eq_true.mpr
    intro c hc
    unfold constClean
    rw [hNoDecl c hc]
    simp [List.all_eq_true.mpr (hStd c hc)]
  simp [hMod]

#print axioms olean_audit_accept_implies_no_custom_axiom_decl
#print axioms olean_audit_accept_implies_standard_axioms_only
#print axioms sorryAx_transitive_always_rejected
#print axioms kernel_trust_transitive_always_rejected
#print axioms custom_axiom_transitive_always_rejected
#print axioms macro_or_attr_axiom_decl_always_rejected
#print axioms missing_ok_sentinel_always_rejected
#print axioms nonzero_audit_rc_always_rejected
#print axioms clean_standard_module_accepted

end ProofGateOleanEnvAxiomAudit
