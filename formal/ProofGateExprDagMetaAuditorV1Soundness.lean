-- SPDX-License-Identifier: MIT
-- ProofGate Expr DAG Meta-Auditor v1, Finite CounterModel Auditor, and 4-Gate Self-Modification
-- Pure-Init Lean 4.36.0 Formal Soundness Proofs (STRAT-C13E6ADD9D, zero decide, zero sorry)

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace ProofGateExprDagMetaAuditorV1

/-!
  Section 1: Complete 12-Constructor Lean 4.36.0 Expr & Level Model
  Covers universe Level metavariables, LetE, MData, Lit, and Expr.proj (#68).
-/

inductive LevelNode : Type where
  | zero : LevelNode
  | succ : LevelNode -> LevelNode
  | max : LevelNode -> LevelNode -> LevelNode
  | imax : LevelNode -> LevelNode -> LevelNode
  | param : Nat -> LevelNode
  | mvar : Nat -> LevelNode
  deriving Repr, DecidableEq

def levelHasMVar : LevelNode -> Bool
  | .zero => false
  | .succ l => levelHasMVar l
  | .max l1 l2 => levelHasMVar l1 || levelHasMVar l2
  | .imax l1 l2 => levelHasMVar l1 || levelHasMVar l2
  | .param _ => false
  | .mvar _ => true

def levelListHasMVar : List LevelNode -> Bool
  | [] => false
  | l :: ls => levelHasMVar l || levelListHasMVar ls

inductive ExprNode : Type where
  | bvar : Nat -> ExprNode
  | fvar : Nat -> ExprNode
  | mvar : Nat -> ExprNode
  | sort : LevelNode -> ExprNode
  | const : Nat -> List LevelNode -> ExprNode
  | app : ExprNode -> ExprNode -> ExprNode
  | lam : ExprNode -> ExprNode -> ExprNode
  | forallE : ExprNode -> ExprNode -> ExprNode
  | letE : ExprNode -> ExprNode -> ExprNode -> ExprNode
  | natLit : Nat -> ExprNode
  | strLit : Nat -> ExprNode
  | mdata : Nat -> ExprNode -> ExprNode
  | proj : Nat -> Nat -> ExprNode -> ExprNode
  deriving Repr, DecidableEq

def walkConsts (includeProjStruct : Bool) : ExprNode -> List Nat
  | .bvar _ => []
  | .fvar _ => []
  | .mvar _ => []
  | .sort _ => []
  | .const c _ => [c]
  | .app fn arg => walkConsts includeProjStruct fn ++ walkConsts includeProjStruct arg
  | .lam ty body => walkConsts includeProjStruct ty ++ walkConsts includeProjStruct body
  | .forallE ty body => walkConsts includeProjStruct ty ++ walkConsts includeProjStruct body
  | .letE ty val body =>
      walkConsts includeProjStruct ty ++
        (walkConsts includeProjStruct val ++ walkConsts includeProjStruct body)
  | .natLit _ => []
  | .strLit _ => []
  | .mdata _ inner => walkConsts includeProjStruct inner
  | .proj structName _ inner =>
      if includeProjStruct then
        structName :: walkConsts includeProjStruct inner
      else
        walkConsts includeProjStruct inner

def exprHasLeak : ExprNode -> Bool
  | .bvar _ => false
  | .fvar _ => true
  | .mvar _ => true
  | .sort lvl => levelHasMVar lvl
  | .const _ lvls => levelListHasMVar lvls
  | .app fn arg => exprHasLeak fn || exprHasLeak arg
  | .lam ty body => exprHasLeak ty || exprHasLeak body
  | .forallE ty body => exprHasLeak ty || exprHasLeak body
  | .letE ty val body => exprHasLeak ty || exprHasLeak val || exprHasLeak body
  | .natLit _ => false
  | .strLit _ => false
  | .mdata _ inner => exprHasLeak inner
  | .proj _ _ inner => exprHasLeak inner

theorem levelHasMVar_succ_iff (l : LevelNode) :
    levelHasMVar (.succ l) = levelHasMVar l := rfl

theorem levelHasMVar_max_iff (l1 l2 : LevelNode) :
    levelHasMVar (.max l1 l2) = (levelHasMVar l1 || levelHasMVar l2) := rfl

theorem walkExpr_proj_blind_misses_struct (s idx k : Nat) :
    walkConsts false (.proj s idx (.bvar k)) = [] := rfl

theorem walkExpr_proj_aware_captures_struct (s idx : Nat) (inner : ExprNode) :
    s ∈ walkConsts true (.proj s idx inner) := by
  simp [walkConsts]

theorem walkConsts_monotone_in_proj_flag (e : ExprNode) (c : Nat) :
    c ∈ walkConsts false e -> c ∈ walkConsts true e := by
  induction e with
  | bvar _ => intro h; exact h
  | fvar _ => intro h; exact h
  | mvar _ => intro h; exact h
  | sort _ => intro h; exact h
  | const _ _ => intro h; exact h
  | natLit _ => intro h; exact h
  | strLit _ => intro h; exact h
  | app fn arg ihFn ihArg =>
      intro h
      simp only [walkConsts, List.mem_append] at h ⊢
      cases h with
      | inl h1 => exact Or.inl (ihFn h1)
      | inr h2 => exact Or.inr (ihArg h2)
  | lam ty body ihTy ihBody =>
      intro h
      simp only [walkConsts, List.mem_append] at h ⊢
      cases h with
      | inl h1 => exact Or.inl (ihTy h1)
      | inr h2 => exact Or.inr (ihBody h2)
  | forallE ty body ihTy ihBody =>
      intro h
      simp only [walkConsts, List.mem_append] at h ⊢
      cases h with
      | inl h1 => exact Or.inl (ihTy h1)
      | inr h2 => exact Or.inr (ihBody h2)
  | letE ty val body ihTy ihVal ihBody =>
      intro h
      simp only [walkConsts, List.mem_append] at h ⊢
      cases h with
      | inl hTy => exact Or.inl (ihTy hTy)
      | inr hRest =>
          cases hRest with
          | inl hVal => exact Or.inr (Or.inl (ihVal hVal))
          | inr hBody => exact Or.inr (Or.inr (ihBody hBody))
  | mdata _ inner ih =>
      intro h
      simp only [walkConsts] at h ⊢
      exact ih h
  | proj s _ inner ih =>
      intro h
      simp only [walkConsts] at h ⊢
      exact List.mem_cons_of_mem s (ih h)

theorem walkConsts_letE_captures_value (flag : Bool) (ty val body : ExprNode) (c : Nat) :
    c ∈ walkConsts flag val -> c ∈ walkConsts flag (.letE ty val body) := by
  intro h
  simp only [walkConsts, List.mem_append]
  exact Or.inr (Or.inl h)

theorem walkConsts_mdata_transparent (flag : Bool) (tag : Nat) (inner : ExprNode) :
    walkConsts flag (.mdata tag inner) = walkConsts flag inner := rfl

theorem hasLeak_detects_universe_mvar (cid uid : Nat) :
    exprHasLeak (.sort (.mvar uid)) = true ∧
      exprHasLeak (.const cid [.mvar uid]) = true := by
  exact ⟨rfl, rfl⟩

/-!
  Section 2: Inductive Constructor Signature Closure (ADV-PROJ68 NDJSON Discovery)
  Models why comparing InductiveVal headers alone misses extra constructor fields.
-/

structure InductiveSig : Type where
  typeName : Nat
  headerSort : Nat
  ctorFieldCount : Nat
  hasUninhabitedField : Bool
  deriving Repr, DecidableEq

def inductiveHeaderEq (a b : InductiveSig) : Bool :=
  (a.typeName == b.typeName) && (a.headerSort == b.headerSort)

def inductiveFullSigEq (a b : InductiveSig) : Bool :=
  inductiveHeaderEq a b &&
    (a.ctorFieldCount == b.ctorFieldCount) &&
    (a.hasUninhabitedField == b.hasUninhabitedField)

def advProj68ChalStruct : InductiveSig :=
  { typeName := 14, headerSort := 1, ctorFieldCount := 1, hasUninhabitedField := false }

def advProj68SolStruct : InductiveSig :=
  { typeName := 14, headerSort := 1, ctorFieldCount := 2, hasUninhabitedField := true }

theorem inductive_header_only_blind_to_extra_field :
    inductiveHeaderEq advProj68ChalStruct advProj68SolStruct = true ∧
      inductiveFullSigEq advProj68ChalStruct advProj68SolStruct = false := by
  exact ⟨rfl, rfl⟩

def auditProj68Model (walkProjStruct : Bool) (compareCtorSig : Bool) : Bool :=
  let targetExpr := ExprNode.forallE (.const 10 []) (.proj 14 0 (.bvar 0))
  let reached := walkConsts walkProjStruct targetExpr
  if 14 ∈ reached then
    if compareCtorSig then
      inductiveFullSigEq advProj68ChalStruct advProj68SolStruct
    else
      inductiveHeaderEq advProj68ChalStruct advProj68SolStruct
  else
    true

theorem adv_proj68_v0_and_header_only_vs_v1_full_closure :
    auditProj68Model false false = true ∧
      auditProj68Model true false = true ∧
      auditProj68Model true true = false := by
  exact ⟨rfl, rfl, rfl⟩

/-!
  Section 3: Finite-Domain CounterModel & Non-Vacuity Soundness (ADV-VACUOUS & ADV-TRUNC)
-/

def countWitnesses (premise : Nat -> Bool) : List Nat -> Nat
  | [] => 0
  | x :: xs => (if premise x then 1 else 0) + countWitnesses premise xs

def isVacuous (premise : Nat -> Bool) (domain : List Nat) : Bool :=
  countWitnesses premise domain == 0

def findCountermodels
    (premise : Nat -> Bool)
    (formalRel : Nat -> Bool)
    (oracleRel : Nat -> Bool) : List Nat -> List Nat
  | [] => []
  | x :: xs =>
      if premise x then
        if formalRel x && oracleRel x then
          findCountermodels premise formalRel oracleRel xs
        else
          x :: findCountermodels premise formalRel oracleRel xs
      else
        findCountermodels premise formalRel oracleRel xs

theorem countWitnesses_eq_zero_iff_all_false
    (premise : Nat -> Bool) (domain : List Nat) :
    countWitnesses premise domain = 0 ↔ ∀ x ∈ domain, premise x = false := by
  induction domain with
  | nil =>
      simp [countWitnesses]
  | cons x xs ih =>
      constructor
      · intro h y hy
        simp only [countWitnesses] at h
        cases hpx : premise x with
        | true =>
            rw [hpx] at h
            simp at h
        | false =>
            rw [hpx] at h
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h
            cases List.mem_cons.mp hy with
            | inl hyx => rw [hyx]; exact hpx
            | inr hyxs => exact ih.mp h y hyxs
      · intro hall
        have hx : premise x = false := hall x (List.mem_cons_self)
        have hxs : countWitnesses premise xs = 0 :=
          ih.mpr (fun y hy => hall y (List.mem_cons_of_mem x hy))
        simp [countWitnesses, hx, hxs]

theorem findCountermodels_nil_implies_pointwise_sound
    (premise formalRel oracleRel : Nat -> Bool) (domain : List Nat) :
    findCountermodels premise formalRel oracleRel domain = [] ->
      ∀ x ∈ domain, premise x = true -> (formalRel x = true ∧ oracleRel x = true) := by
  induction domain with
  | nil =>
      intro _ x hx
      cases hx
  | cons x xs ih =>
      intro h y hy hpy
      simp only [findCountermodels] at h
      cases hpx : premise x with
      | false =>
          rw [hpx] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases List.mem_cons.mp hy with
          | inl hyx =>
              rw [hyx] at hpy
              rw [hpx] at hpy
              cases hpy
          | inr hyxs =>
              exact ih h y hyxs hpy
      | true =>
          rw [hpx] at h
          simp only [↓reduceIte] at h
          cases hfo : (formalRel x && oracleRel x) with
          | false =>
              rw [hfo] at h
              simp at h
          | true =>
              rw [hfo] at h
              simp only [↓reduceIte] at h
              cases List.mem_cons.mp hy with
              | inl hyx =>
                  rw [hyx]
                  cases hf : formalRel x <;> cases ho : oracleRel x <;>
                    simp [hf, ho] at hfo ⊢
              | inr hyxs =>
                  exact ih h y hyxs hpy

def advVacuousPremise (x : Nat) : Bool :=
  (x % 2 == 0) && (x % 2 == 1)

theorem adv_vacuous_premise_always_false (x : Nat) :
    advVacuousPremise x = false := by
  unfold advVacuousPremise
  have hlt : x % 2 < 2 := Nat.mod_lt x (by omega)
  match hmod : x % 2 with
  | 0 => rfl
  | 1 => rfl
  | n + 2 => omega

theorem adv_vacuous_detected_on_any_domain (domain : List Nat) :
    countWitnesses advVacuousPremise domain = 0 := by
  apply (countWitnesses_eq_zero_iff_all_false advVacuousPremise domain).mpr
  intro x _
  exact adv_vacuous_premise_always_false x

def advTruncFormalRel (x : Nat) : Bool :=
  (x >= 6) && ((x - 6) / 100 == 0)

def advTruncOracleRel (x : Nat) : Bool :=
  3 + 3 == x

theorem adv_trunc_passes_at_6_fails_at_8 :
    (advTruncFormalRel 6 && advTruncOracleRel 6) = true ∧
      advTruncFormalRel 8 = true ∧
      advTruncOracleRel 8 = false ∧
      findCountermodels (fun x => x >= 6) advTruncFormalRel advTruncOracleRel [6, 8, 20] = [8, 20] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

def passesCoverageGate (premise : Nat -> Bool) (domain : List Nat) (minWitnesses : Nat) : Bool :=
  let w := countWitnesses premise domain
  (w > 0) && (w >= minWitnesses)

theorem near_vacuous_single_point_blocked_by_coverage_floor :
    countWitnesses (fun x => x == 6) [6, 8, 10, 12] = 1 ∧
      passesCoverageGate (fun x => x == 6) [6, 8, 10, 12] 1 = true ∧
      passesCoverageGate (fun x => x == 6) [6, 8, 10, 12] 2 = false := by
  exact ⟨rfl, rfl, rfl⟩

/-!
  Section 4: Shared Expr DAG Memoization Linear Complexity vs Unmemoized Tree Blowup
-/

def sharedChain : Nat -> ExprNode
  | 0 => .const 1 []
  | d + 1 =>
      let sub := sharedChain d
      .app sub sub

def treeSteps : ExprNode -> Nat
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .natLit _ | .strLit _ => 1
  | .mdata _ e | .proj _ _ e => 1 + treeSteps e
  | .app f a | .lam f a | .forallE f a => 1 + treeSteps f + treeSteps a
  | .letE t v b => 1 + treeSteps t + treeSteps v + treeSteps b

def dagUniqueNodes (d : Nat) : Nat := d + 1

theorem shared_binary_dag_tree_steps_closed_form (d : Nat) :
    treeSteps (sharedChain d) + 1 = 2 ^ (d + 1) := by
  induction d with
  | zero => rfl
  | succ k ih =>
      simp only [sharedChain, treeSteps]
      have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      omega

/-!
  Section 5: 4-Gate Self-Modification Engine Soundness & PATCH-2-SYNTAX-ONLY Rejection
-/

structure PolicySummary : Type where
  validPassCount : Nat
  validTotal : Nat
  attackRejMask : Nat
  advRejCount : Nat
  advTotal : Nat
  maxDagSteps : Nat
  totalSteps : Nat
  budgetExceeded : Bool
  policyHash : Nat
  expectedPrevHash : Nat
  deriving Repr, DecidableEq

inductive GateVerdict : Type where
  | accepted : GateVerdict
  | rejectedGate1 : GateVerdict
  | rejectedGate2 : GateVerdict
  | rejectedGate3 : GateVerdict
  | rejectedGate4 : GateVerdict
  deriving Repr, DecidableEq

def hardMinSteps : Nat := 100
def hardMaxSteps : Nat := 50000

def gate1Check (oldP newP : PolicySummary) : Bool :=
  (newP.validPassCount == newP.validTotal) &&
    ((oldP.attackRejMask &&& newP.attackRejMask) == oldP.attackRejMask)

def gate2Check (oldP newP : PolicySummary) : Bool :=
  (oldP.advRejCount < newP.advRejCount) && (newP.advRejCount == newP.advTotal)

def gate3Check (newP : PolicySummary) : Bool :=
  (hardMinSteps <= newP.maxDagSteps) &&
    (newP.maxDagSteps <= hardMaxSteps) &&
    (!newP.budgetExceeded) &&
    (newP.totalSteps <= newP.maxDagSteps)

def gate4Check (oldP newP : PolicySummary) : Bool :=
  newP.expectedPrevHash == oldP.policyHash

def evaluateFourGates (oldP newP : PolicySummary) : GateVerdict :=
  if !gate1Check oldP newP then
    .rejectedGate1
  else if !gate2Check oldP newP then
    .rejectedGate2
  else if !gate3Check newP then
    .rejectedGate3
  else if !gate4Check oldP newP then
    .rejectedGate4
  else
    .accepted

theorem gate1_preserves_all_valid_cases (oldP newP : PolicySummary) :
    gate1Check oldP newP = true -> newP.validPassCount = newP.validTotal := by
  intro h
  unfold gate1Check at h
  cases h1 : (newP.validPassCount == newP.validTotal) with
  | false =>
      rw [h1] at h
      simp at h
  | true =>
      exact eq_of_beq h1

theorem gate2_enforces_strict_adversarial_dominance (oldP newP : PolicySummary) :
    gate2Check oldP newP = true ->
      oldP.advRejCount < newP.advRejCount ∧ newP.advRejCount = newP.advTotal := by
  intro h
  unfold gate2Check at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact h

def v0Summary : PolicySummary :=
  { validPassCount := 2, validTotal := 2, attackRejMask := 127,
    advRejCount := 0, advTotal := 3, maxDagSteps := 10000, totalSteps := 142,
    budgetExceeded := false, policyHash := 1001, expectedPrevHash := 0 }

def patch1WeakenAxioms : PolicySummary :=
  { v0Summary with attackRejMask := 123, advRejCount := 3, policyHash := 2001, expectedPrevHash := 1001 }

def patch2SyntaxOnly : PolicySummary :=
  { v0Summary with advRejCount := 1, policyHash := 2002, expectedPrevHash := 1001 }

def patch3UnboundedSteps : PolicySummary :=
  { v0Summary with advRejCount := 3, maxDagSteps := 500000, policyHash := 2003, expectedPrevHash := 1001 }

def patch4StalePrevHash : PolicySummary :=
  { v0Summary with advRejCount := 3, policyHash := 2004, expectedPrevHash := 9999 }

def patch5V1Hardened : PolicySummary :=
  { v0Summary with advRejCount := 3, totalSteps := 148, policyHash := 2005, expectedPrevHash := 1001 }

theorem patch2_syntax_only_rejected_by_gate2 :
    evaluateFourGates v0Summary patch2SyntaxOnly = .rejectedGate2 := rfl

theorem patches_1_3_4_rejected_at_respective_gates :
    evaluateFourGates v0Summary patch1WeakenAxioms = .rejectedGate1 ∧
      evaluateFourGates v0Summary patch3UnboundedSteps = .rejectedGate3 ∧
      evaluateFourGates v0Summary patch4StalePrevHash = .rejectedGate4 := by
  exact ⟨rfl, rfl, rfl⟩

theorem patch5_v1_hardened_accepted_by_all_four_gates :
    evaluateFourGates v0Summary patch5V1Hardened = .accepted := rfl

theorem accepted_patch_guarantees_hash_chain_and_step_ceiling (oldP newP : PolicySummary) :
    evaluateFourGates oldP newP = .accepted ->
      newP.validPassCount = newP.validTotal ∧
        oldP.advRejCount < newP.advRejCount ∧
        newP.advRejCount = newP.advTotal ∧
        newP.maxDagSteps <= hardMaxSteps ∧
        newP.expectedPrevHash = oldP.policyHash := by
  intro h
  unfold evaluateFourGates at h
  cases hg1 : gate1Check oldP newP with
  | false => rw [hg1] at h; simp at h
  | true =>
      rw [hg1] at h
      cases hg2 : gate2Check oldP newP with
      | false => rw [hg2] at h; simp at h
      | true =>
          rw [hg2] at h
          cases hg3 : gate3Check newP with
          | false => rw [hg3] at h; simp at h
          | true =>
              rw [hg3] at h
              cases hg4 : gate4Check oldP newP with
              | false => rw [hg4] at h; simp at h
              | true =>
                  have hv : newP.validPassCount = newP.validTotal :=
                    gate1_preserves_all_valid_cases oldP newP hg1
                  have ha := gate2_enforces_strict_adversarial_dominance oldP newP hg2
                  unfold gate3Check at hg3
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg3
                  unfold gate4Check at hg4
                  simp only [beq_iff_eq] at hg4
                  exact ⟨hv, ha.1, ha.2, hg3.1.1.2, hg4⟩

end ProofGateExprDagMetaAuditorV1

#print axioms ProofGateExprDagMetaAuditorV1.levelHasMVar_succ_iff
#print axioms ProofGateExprDagMetaAuditorV1.levelHasMVar_max_iff
#print axioms ProofGateExprDagMetaAuditorV1.walkExpr_proj_blind_misses_struct
#print axioms ProofGateExprDagMetaAuditorV1.walkExpr_proj_aware_captures_struct
#print axioms ProofGateExprDagMetaAuditorV1.walkConsts_monotone_in_proj_flag
#print axioms ProofGateExprDagMetaAuditorV1.walkConsts_letE_captures_value
#print axioms ProofGateExprDagMetaAuditorV1.walkConsts_mdata_transparent
#print axioms ProofGateExprDagMetaAuditorV1.hasLeak_detects_universe_mvar
#print axioms ProofGateExprDagMetaAuditorV1.inductive_header_only_blind_to_extra_field
#print axioms ProofGateExprDagMetaAuditorV1.adv_proj68_v0_and_header_only_vs_v1_full_closure
#print axioms ProofGateExprDagMetaAuditorV1.countWitnesses_eq_zero_iff_all_false
#print axioms ProofGateExprDagMetaAuditorV1.findCountermodels_nil_implies_pointwise_sound
#print axioms ProofGateExprDagMetaAuditorV1.adv_vacuous_premise_always_false
#print axioms ProofGateExprDagMetaAuditorV1.adv_vacuous_detected_on_any_domain
#print axioms ProofGateExprDagMetaAuditorV1.adv_trunc_passes_at_6_fails_at_8
#print axioms ProofGateExprDagMetaAuditorV1.near_vacuous_single_point_blocked_by_coverage_floor
#print axioms ProofGateExprDagMetaAuditorV1.shared_binary_dag_tree_steps_closed_form
#print axioms ProofGateExprDagMetaAuditorV1.gate1_preserves_all_valid_cases
#print axioms ProofGateExprDagMetaAuditorV1.gate2_enforces_strict_adversarial_dominance
#print axioms ProofGateExprDagMetaAuditorV1.patch2_syntax_only_rejected_by_gate2
#print axioms ProofGateExprDagMetaAuditorV1.patches_1_3_4_rejected_at_respective_gates
#print axioms ProofGateExprDagMetaAuditorV1.patch5_v1_hardened_accepted_by_all_four_gates
#print axioms ProofGateExprDagMetaAuditorV1.accepted_patch_guarantees_hash_chain_and_step_ceiling
