-- SPDX-License-Identifier: MIT
set_option autoImplicit false
set_option warningAsError true

namespace ProofGateCoreV16CanonPatch

/-- Scope-stack model for canonical lean_gate.py section/namespace variable tracking (PG-CORE-D2a). -/
inductive ScopeKind where
  | ns
  | sec
  deriving DecidableEq, Repr

structure ScopeFrame where
  kind : ScopeKind
  hasVacuousVar : Bool
  deriving DecidableEq, Repr

structure ScopeState where
  topHasVacuousVar : Bool
  stack : List ScopeFrame
  deriving DecidableEq, Repr

def anyFrameVacuous : List ScopeFrame -> Bool
  | [] => false
  | f :: fs => f.hasVacuousVar || anyFrameVacuous fs

def hasActiveVacuousVar (st : ScopeState) : Bool :=
  st.topHasVacuousVar || anyFrameVacuous st.stack

def enterSection (st : ScopeState) : ScopeState :=
  { st with stack := { kind := .sec, hasVacuousVar := false } :: st.stack }

def enterNamespace (st : ScopeState) : ScopeState :=
  { st with stack := { kind := .ns, hasVacuousVar := false } :: st.stack }

def declareVariable (st : ScopeState) (isVacuous : Bool) : ScopeState :=
  match st.stack with
  | [] => { st with topHasVacuousVar := st.topHasVacuousVar || isVacuous }
  | f :: fs => { st with stack := { f with hasVacuousVar := f.hasVacuousVar || isVacuous } :: fs }

def exitScope (st : ScopeState) : ScopeState :=
  match st.stack with
  | [] => st
  | _ :: fs => { st with stack := fs }

theorem top_var_vacuity_propagates (st : ScopeState)
    (htop : st.topHasVacuousVar = true) :
    hasActiveVacuousVar (enterSection (enterNamespace st)) = true := by
  simp [hasActiveVacuousVar, enterSection, enterNamespace, htop]

theorem section_var_vacuity_active_inside (st : ScopeState) :
    hasActiveVacuousVar (declareVariable (enterSection st) true) = true := by
  simp [hasActiveVacuousVar, declareVariable, enterSection, anyFrameVacuous]

theorem section_end_isolates_vacuous_var (st : ScopeState)
    (hclean : hasActiveVacuousVar st = false) :
    hasActiveVacuousVar (exitScope (declareVariable (enterSection st) true)) = false := by
  simpa [exitScope, declareVariable, enterSection] using hclean

theorem nested_section_pop_preserves_outer_vacuity (st : ScopeState) :
    hasActiveVacuousVar (exitScope (enterSection (declareVariable (enterSection st) true))) = true := by
  simp [hasActiveVacuousVar, exitScope, enterSection, declareVariable, anyFrameVacuous]

theorem empty_stack_exit_safe (b : Bool) :
    exitScope { topHasVacuousVar := b, stack := [] } = { topHasVacuousVar := b, stack := [] } := by
  rfl

/-- Strict-mode metaprogramming escape model without requiring unsafe (PG-CORE-D3). -/
structure LeanDeclAuditInput where
  strict : Bool
  hasUnsafe : Bool
  hasMetaprog : Bool
  hasActiveVacVar : Bool
  hasLocalVac : Bool
  missingPrintAxioms : Bool
  deriving DecidableEq, Repr

def canonLeanAccepted (x : LeanDeclAuditInput) : Bool :=
  !x.hasUnsafe &&
  !(x.strict && x.hasMetaprog) &&
  !x.hasActiveVacVar &&
  !x.hasLocalVac &&
  !(x.strict && x.missingPrintAxioms)

theorem metaprog_no_unsafe_rejected_strict (x : LeanDeclAuditInput)
    (hstrict : x.strict = true)
    (hmeta : x.hasMetaprog = true) :
    canonLeanAccepted x = false := by
  simp [canonLeanAccepted, hstrict, hmeta]

theorem section_vacuous_var_rejects_decl (x : LeanDeclAuditInput)
    (hvac : x.hasActiveVacVar = true) :
    canonLeanAccepted x = false := by
  simp [canonLeanAccepted, hvac]

theorem clean_decl_accepted_strict :
    canonLeanAccepted {
      strict := true,
      hasUnsafe := false,
      hasMetaprog := false,
      hasActiveVacVar := false,
      hasLocalVac := false,
      missingPrintAxioms := false
    } = true := by
  rfl

/-- Six-pillar PG-CORE-D1..D6 conjunction soundness. -/
def allSixPillarsPass (d1 d2 d3 d4 d5 d6 : Bool) : Bool :=
  d1 && d2 && d3 && d4 && d5 && d6

theorem any_pillar_fail_rejects_d2 (d1 d3 d4 d5 d6 : Bool) :
    allSixPillarsPass d1 false d3 d4 d5 d6 = false := by
  cases d1 <;> rfl

theorem any_pillar_fail_rejects_d3 (d1 d2 d4 d5 d6 : Bool) :
    allSixPillarsPass d1 d2 false d4 d5 d6 = false := by
  cases d1 <;> cases d2 <;> rfl

theorem all_six_pillars_iff (d1 d2 d3 d4 d5 d6 : Bool) :
    allSixPillarsPass d1 d2 d3 d4 d5 d6 = true ↔
      d1 = true ∧ d2 = true ∧ d3 = true ∧ d4 = true ∧ d5 = true ∧ d6 = true := by
  cases d1 <;> cases d2 <;> cases d3 <;> cases d4 <;> cases d5 <;> cases d6 <;>
    simp [allSixPillarsPass]

theorem canon_patch_reject_monotone (a b : Bool)
    (hab : a = true -> b = true)
    (ha : a = true) : b = true :=
  hab ha

end ProofGateCoreV16CanonPatch

#print axioms ProofGateCoreV16CanonPatch.top_var_vacuity_propagates
#print axioms ProofGateCoreV16CanonPatch.section_var_vacuity_active_inside
#print axioms ProofGateCoreV16CanonPatch.section_end_isolates_vacuous_var
#print axioms ProofGateCoreV16CanonPatch.nested_section_pop_preserves_outer_vacuity
#print axioms ProofGateCoreV16CanonPatch.empty_stack_exit_safe
#print axioms ProofGateCoreV16CanonPatch.metaprog_no_unsafe_rejected_strict
#print axioms ProofGateCoreV16CanonPatch.section_vacuous_var_rejects_decl
#print axioms ProofGateCoreV16CanonPatch.clean_decl_accepted_strict
#print axioms ProofGateCoreV16CanonPatch.any_pillar_fail_rejects_d2
#print axioms ProofGateCoreV16CanonPatch.any_pillar_fail_rejects_d3
#print axioms ProofGateCoreV16CanonPatch.all_six_pillars_iff
#print axioms ProofGateCoreV16CanonPatch.canon_patch_reject_monotone
