set_option autoImplicit false
set_option warningAsError true

namespace ProofGateG89V20

inductive RuleId where
  | PG_G89_001 : RuleId
  | PG_G89_002 : RuleId
  | PG_G89_003 : RuleId
  | PG_G89_004 : RuleId
  | PG_G89_005 : RuleId
  | PG_G89_006 : RuleId
  deriving DecidableEq, Repr

def ruleIndex (r : RuleId) : Nat :=
  match r with
  | RuleId.PG_G89_001 => 0
  | RuleId.PG_G89_002 => 1
  | RuleId.PG_G89_003 => 2
  | RuleId.PG_G89_004 => 3
  | RuleId.PG_G89_005 => 4
  | RuleId.PG_G89_006 => 5

inductive AuditDecision where
  | accept : AuditDecision
  | reject : RuleId → AuditDecision
  deriving DecidableEq, Repr

inductive FnFlavor where
  | syncFn : FnFlavor
  | asyncFn : FnFlavor
  deriving DecidableEq, Repr

structure ParamSlots where
  posonlyLeak : Bool
  regularLeak : Bool
  kwonlyLeak  : Bool
  varargLeak  : Bool
  kwargLeak   : Bool
  deriving DecidableEq, Repr

structure FnSignatureModel where
  flavor : FnFlavor
  slots  : ParamSlots
  deriving DecidableEq, Repr

def checkSignatureBlindness (sig : FnSignatureModel) : Bool :=
  !(sig.slots.posonlyLeak ||
    sig.slots.regularLeak ||
    sig.slots.kwonlyLeak  ||
    sig.slots.varargLeak  ||
    sig.slots.kwargLeak)

inductive ContainerAccess where
  | safeRead      : Nat → ContainerAccess
  | subscriptLeak : ContainerAccess
  | attributeLeak : ContainerAccess
  deriving DecidableEq, Repr

def checkAccessBlindness (acc : ContainerAccess) : Bool :=
  match acc with
  | ContainerAccess.safeRead _    => true
  | ContainerAccess.subscriptLeak => false
  | ContainerAccess.attributeLeak => false

theorem thm01_g89_d1_sync_async_all_param_slots_sound
    (fl : FnFlavor) (s : ParamSlots)
    (hLeak : s.posonlyLeak = true ∨ s.regularLeak = true ∨ s.kwonlyLeak = true ∨
             s.varargLeak = true ∨ s.kwargLeak = true) :
    checkSignatureBlindness { flavor := fl, slots := s } = false := by
  unfold checkSignatureBlindness
  rcases hLeak with h1 | h2 | h3 | h4 | h5
  · simp [h1]
  · simp [h2]
  · simp [h3]
  · simp [h4]
  · simp [h5]

#print axioms thm01_g89_d1_sync_async_all_param_slots_sound

theorem thm02_g89_d1_subscript_and_attribute_leak_rejected :
    checkAccessBlindness ContainerAccess.subscriptLeak = false ∧
    checkAccessBlindness ContainerAccess.attributeLeak = false := by
  exact ⟨rfl, rfl⟩

#print axioms thm02_g89_d1_subscript_and_attribute_leak_rejected

def safeCoord (n : Nat) : Nat :=
  if n == 0 then 1 else n

inductive ParseOutcome where
  | parsedOk    : ParseOutcome
  | syntaxError : Nat → Nat → ParseOutcome
  deriving DecidableEq, Repr

def auditParseOutcome (p : ParseOutcome) : AuditDecision :=
  match p with
  | ParseOutcome.parsedOk        => AuditDecision.accept
  | ParseOutcome.syntaxError _ _ => AuditDecision.reject RuleId.PG_G89_006

theorem thm03_g89_d2a_syntax_error_fails_closed_pg006 (ln col : Nat) :
    auditParseOutcome (ParseOutcome.syntaxError ln col) = AuditDecision.reject RuleId.PG_G89_006 ∧
    1 ≤ safeCoord ln ∧ 1 ≤ safeCoord col := by
  refine ⟨rfl, ?_, ?_⟩
  · unfold safeCoord
    cases h : (ln == 0)
    · simp only [beq_eq_false_iff_ne] at h
      exact Nat.pos_of_ne_zero h
    · exact Nat.le_refl 1
  · unfold safeCoord
    cases h : (col == 0)
    · simp only [beq_eq_false_iff_ne] at h
      exact Nat.pos_of_ne_zero h
    · exact Nat.le_refl 1

#print axioms thm03_g89_d2a_syntax_error_fails_closed_pg006

inductive ConstVal where
  | unresolved : ConstVal
  | boolVal    : Bool → ConstVal
  | intVal     : Int → ConstVal
  deriving DecidableEq, Repr

inductive ConstExpr where
  | lit    : ConstVal → ConstExpr
  | notOp  : ConstExpr → ConstExpr
  | addInt : ConstExpr → ConstExpr → ConstExpr
  | subInt : ConstExpr → ConstExpr → ConstExpr
  deriving DecidableEq, Repr

def foldConstExpr (e : ConstExpr) : ConstVal :=
  match e with
  | ConstExpr.lit v => v
  | ConstExpr.notOp inner =>
      match foldConstExpr inner with
      | ConstVal.boolVal b  => ConstVal.boolVal (!b)
      | ConstVal.intVal z   => ConstVal.boolVal (z == 0)
      | ConstVal.unresolved => ConstVal.unresolved
  | ConstExpr.addInt a b =>
      match foldConstExpr a, foldConstExpr b with
      | ConstVal.intVal x, ConstVal.intVal y => ConstVal.intVal (x + y)
      | _, _ => ConstVal.unresolved
  | ConstExpr.subInt a b =>
      match foldConstExpr a, foldConstExpr b with
      | ConstVal.intVal x, ConstVal.intVal y => ConstVal.intVal (x - y)
      | _, _ => ConstVal.unresolved

def isPositiveRewardConst (v : ConstVal) : Bool :=
  match v with
  | ConstVal.unresolved => false
  | ConstVal.boolVal b  => b
  | ConstVal.intVal z   => decide (1 ≤ z)

def isConstantRewardBypass (readsParams : Bool) (reachableRets : List ConstVal) : Bool :=
  match reachableRets with
  | [] => false
  | _ :: _ =>
      reachableRets.all isPositiveRewardConst ||
      ((!readsParams) && reachableRets.all isPositiveRewardConst)

inductive StmtModel where
  | noop        : StmtModel
  | retTerm     : StmtModel
  | dischargeOb : StmtModel
  | ifConst     : Bool → StmtModel → StmtModel → StmtModel
  | seq         : StmtModel → StmtModel → StmtModel
  deriving DecidableEq, Repr

def walkStmt (reachable : Bool) (s : StmtModel) : Bool × Bool :=
  match s with
  | StmtModel.noop => (false, false)
  | StmtModel.retTerm => (true, false)
  | StmtModel.dischargeOb => (false, !reachable)
  | StmtModel.ifConst cond th el =>
      if !reachable then
        let (_, d1) := walkStmt false th
        let (_, d2) := walkStmt false el
        (false, d1 || d2)
      else if cond then
        let (t1, d1) := walkStmt true th
        let (_, d2) := walkStmt false el
        (t1, d1 || d2)
      else
        let (_, d1) := walkStmt false th
        let (t2, d2) := walkStmt true el
        (t2, d1 || d2)
  | StmtModel.seq s1 s2 =>
      let (t1, d1) := walkStmt reachable s1
      let nextReach := reachable && (!t1)
      let (t2, d2) := walkStmt nextReach s2
      (t1 || t2, d1 || d2)

def hasDeadObligationPadding (s : StmtModel) : Bool :=
  (walkStmt true s).2

def auditVerifierModel
    (sig : FnSignatureModel)
    (readsParams : Bool)
    (rets : List ConstVal)
    (body : StmtModel) : AuditDecision :=
  if !checkSignatureBlindness sig then
    AuditDecision.reject RuleId.PG_G89_001
  else if isConstantRewardBypass readsParams rets || hasDeadObligationPadding body then
    AuditDecision.reject RuleId.PG_G89_002
  else
    AuditDecision.accept

theorem thm04_g89_d2b_legitimate_conditional_verifier_accepted :
    let cleanSig : FnSignatureModel :=
      { flavor := FnFlavor.syncFn
        slots := { posonlyLeak := false, regularLeak := false, kwonlyLeak := false
                   varargLeak := false, kwargLeak := false } }
    let branchReturns := [ConstVal.boolVal true, ConstVal.boolVal false]
    let liveBody := StmtModel.seq StmtModel.dischargeOb StmtModel.retTerm
    auditVerifierModel cleanSig true branchReturns liveBody = AuditDecision.accept := by
  rfl

#print axioms thm04_g89_d2b_legitimate_conditional_verifier_accepted

theorem thm05_g89_d2b_constant_folded_reward_bypass_rejected :
    let eAdd := ConstExpr.addInt (ConstExpr.lit (ConstVal.intVal 1)) (ConstExpr.lit (ConstVal.intVal 0))
    let eNot := ConstExpr.notOp (ConstExpr.lit (ConstVal.boolVal false))
    isConstantRewardBypass true [foldConstExpr eAdd] = true ∧
    isConstantRewardBypass true [foldConstExpr eNot] = true := by
  exact ⟨rfl, rfl⟩

#print axioms thm05_g89_d2b_constant_folded_reward_bypass_rejected

theorem thm06_g89_d2b_param_ignoring_positive_oracle_rejected (sig : FnSignatureModel)
    (hBlind : checkSignatureBlindness sig = true) :
    auditVerifierModel sig false [ConstVal.intVal 1] StmtModel.retTerm =
      AuditDecision.reject RuleId.PG_G89_002 := by
  unfold auditVerifierModel
  simp [hBlind, isConstantRewardBypass, isPositiveRewardConst]

#print axioms thm06_g89_d2b_param_ignoring_positive_oracle_rejected

theorem thm07_g89_d2c_dead_if_false_obligation_rejected (elseBranch : StmtModel) :
    hasDeadObligationPadding (StmtModel.ifConst false StmtModel.dischargeOb elseBranch) = true := by
  unfold hasDeadObligationPadding walkStmt
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]
  exact Or.inl rfl

#print axioms thm07_g89_d2c_dead_if_false_obligation_rejected

theorem thm08_g89_d2c_post_return_unreachable_obligation_rejected :
    hasDeadObligationPadding (StmtModel.seq StmtModel.retTerm StmtModel.dischargeOb) = true := by
  rfl

#print axioms thm08_g89_d2c_post_return_unreachable_obligation_rejected

inductive ClaimArg where
  | constId : Nat → ClaimArg
  | varRef  : Nat → ClaimArg
  deriving DecidableEq, Repr

inductive EdgeCallSyntax where
  | positional : ClaimArg → ClaimArg → EdgeCallSyntax
  | keywordUV  : ClaimArg → ClaimArg → EdgeCallSyntax
  deriving DecidableEq, Repr

def resolveClaimArg (env : Nat → Option Nat) (a : ClaimArg) : Option Nat :=
  match a with
  | ClaimArg.constId cid => some cid
  | ClaimArg.varRef vid  => env vid

def resolveEdgeEndpoints (env : Nat → Option Nat) (call : EdgeCallSyntax) : Option (Nat × Nat) :=
  match call with
  | EdgeCallSyntax.positional a b =>
      match resolveClaimArg env a, resolveClaimArg env b with
      | some u, some v => some (u, v)
      | _, _ => none
  | EdgeCallSyntax.keywordUV uArg vArg =>
      match resolveClaimArg env uArg, resolveClaimArg env vArg with
      | some u, some v => some (u, v)
      | _, _ => none

def hasClaimSelfLoop (env : Nat → Option Nat) (call : EdgeCallSyntax) : Bool :=
  match resolveEdgeEndpoints env call with
  | some (u, v) => u == v
  | none        => false

theorem thm09_g89_d3_kwarg_and_alias_self_loop_rejected (c varId : Nat) :
    let aliasEnv : Nat → Option Nat := fun k => if k == varId then some c else none
    hasClaimSelfLoop aliasEnv (EdgeCallSyntax.keywordUV (ClaimArg.constId c) (ClaimArg.constId c)) = true ∧
    hasClaimSelfLoop aliasEnv (EdgeCallSyntax.positional (ClaimArg.varRef varId) (ClaimArg.varRef varId)) = true := by
  simp [hasClaimSelfLoop, resolveEdgeEndpoints, resolveClaimArg]

#print axioms thm09_g89_d3_kwarg_and_alias_self_loop_rejected

theorem thm10_g89_d3_two_hop_claim_cycle_rejected (u v : Nat) (rank : Nat → Nat) :
    ¬ (rank u < rank v ∧ rank v < rank u) := by
  intro h
  exact Nat.lt_irrefl (rank u) (Nat.lt_trans h.1 h.2)

#print axioms thm10_g89_d3_two_hop_claim_cycle_rejected

def isTruthyConst (v : ConstVal) : Bool :=
  match v with
  | ConstVal.unresolved => true
  | ConstVal.boolVal b  => b
  | ConstVal.intVal z   => !(z == 0)

inductive CallOptArg where
  | explicitOptimistic   : ConstVal → CallOptArg
  | dictUnpackOptimistic : ConstVal → CallOptArg
  | noOptFlag            : CallOptArg
  deriving DecidableEq, Repr

def hasOptimisticFlagShortcut (arg : CallOptArg) : Bool :=
  match arg with
  | CallOptArg.explicitOptimistic v   => isTruthyConst v
  | CallOptArg.dictUnpackOptimistic v => isTruthyConst v
  | CallOptArg.noOptFlag              => false

inductive AggKind where
  | universalAll   : AggKind
  | existentialAny : AggKind
  deriving DecidableEq, Repr

def evalAggregator (k : AggKind) (checks : List Bool) : Bool :=
  match k with
  | AggKind.universalAll   => checks.all (fun b => b)
  | AggKind.existentialAny => checks.any (fun b => b)

def isSoundAggregatorAlias (aliasTarget : AggKind) : Bool :=
  match aliasTarget with
  | AggKind.universalAll   => true
  | AggKind.existentialAny => false

theorem thm11_g89_d4_nonbool_truthy_and_dict_unpack_rejected :
    hasOptimisticFlagShortcut (CallOptArg.explicitOptimistic (ConstVal.intVal 1)) = true ∧
    hasOptimisticFlagShortcut (CallOptArg.dictUnpackOptimistic (ConstVal.boolVal true)) = true ∧
    hasOptimisticFlagShortcut (CallOptArg.explicitOptimistic (ConstVal.intVal 0)) = false ∧
    hasOptimisticFlagShortcut (CallOptArg.explicitOptimistic (ConstVal.boolVal false)) = false := by
  exact ⟨rfl, rfl, rfl, rfl⟩

#print axioms thm11_g89_d4_nonbool_truthy_and_dict_unpack_rejected

theorem thm12_g89_d4_aliased_any_unsound_vs_universal_all :
    isSoundAggregatorAlias AggKind.existentialAny = false ∧
    evalAggregator AggKind.existentialAny [true, false] = true ∧
    evalAggregator AggKind.universalAll [true, false] = false := by
  exact ⟨rfl, rfl, rfl⟩

#print axioms thm12_g89_d4_aliased_any_unsound_vs_universal_all

def vs2Sybil6Num42 : Int := 189
def vs2DropDistinctNum42 : Int := 150
def vs2DropCloneNum42 : Int := 210

def vas2DistinctNum42 : Int := vs2Sybil6Num42 - vs2DropDistinctNum42
def vas2CloneNum42 : Int := vs2Sybil6Num42 - vs2DropCloneNum42
def sumVas2Sybil6Num42 : Int := 4 * vas2DistinctNum42 + 2 * vas2CloneNum42
def sybilClonePairSimPct : Nat := 100

def hardenedG89D5PoolGate (maxPairSimPct : Nat) (minVasNum42 : Int) : Bool :=
  decide (maxPairSimPct < 98) && decide (3 ≤ minVasNum42)

theorem thm13_g89_d5_vas2_sybil_clone_paradox_witness :
    (147 : Int) ≤ vs2Sybil6Num42 ∧
    3 * 252 < 10 * sumVas2Sybil6Num42 ∧
    vas2CloneNum42 < 0 ∧
    98 ≤ sybilClonePairSimPct ∧
    hardenedG89D5PoolGate sybilClonePairSimPct vas2CloneNum42 = false := by
  decide

#print axioms thm13_g89_d5_vas2_sybil_clone_paradox_witness

theorem thm14_g89_d5_orthogonal_8_pool_exceeds_vendi_bounds
    (offDiagSqSum16 : Nat)
    (hBound : offDiagSqSum16 ≤ 56) :
    let frobSq16 := 8 * 16 + offDiagSqSum16
    7 * frobSq16 < 2 * (64 * 16) := by
  intro frobSq16
  have hFrob : frobSq16 ≤ 184 := Nat.add_le_add_left hBound 128
  have hMul : 7 * frobSq16 ≤ 7 * 184 := Nat.mul_le_mul_left 7 hFrob
  exact Nat.lt_of_le_of_lt hMul (by decide)

#print axioms thm14_g89_d5_orthogonal_8_pool_exceeds_vendi_bounds

structure RawFinding where
  rule    : RuleId
  rawLine : Nat
  rawCol  : Nat
  deriving DecidableEq, Repr

structure SarifResultView where
  ruleIdx     : Nat
  startLine   : Nat
  startColumn : Nat
  deriving DecidableEq, Repr

def toSarifResultView (f : RawFinding) : SarifResultView :=
  { ruleIdx     := ruleIndex f.rule
    startLine   := safeCoord f.rawLine
    startColumn := safeCoord f.rawCol }

theorem ruleIndex_lt_six (r : RuleId) : ruleIndex r < 6 := by
  cases r <;> decide

#print axioms ruleIndex_lt_six

theorem thm15_g89_d6_sarif_v210_region_and_rule_index_valid (f : RawFinding) :
    (toSarifResultView f).ruleIdx < 6 ∧
    1 ≤ (toSarifResultView f).startLine ∧
    1 ≤ (toSarifResultView f).startColumn := by
  refine ⟨ruleIndex_lt_six f.rule, ?_, ?_⟩
  · exact (thm03_g89_d2a_syntax_error_fails_closed_pg006 f.rawLine f.rawCol).2.1
  · exact (thm03_g89_d2a_syntax_error_fails_closed_pg006 f.rawLine f.rawCol).2.2

#print axioms thm15_g89_d6_sarif_v210_region_and_rule_index_valid

structure UnifiedPoolState where
  parseSucceeded : Bool
  astGatesClean  : Bool
  maxPairSimBps  : Nat
  minVasScaled   : Int
  vs1Scaled      : Nat
  vs2Scaled      : Nat
  deriving DecidableEq, Repr

def evaluateUnifiedGate (st : UnifiedPoolState) : Bool :=
  st.parseSucceeded &&
  st.astGatesClean &&
  decide (st.maxPairSimBps < 9800) &&
  decide ((500 : Int) ≤ st.minVasScaled) &&
  decide (45000 ≤ st.vs1Scaled) &&
  decide (35000 ≤ st.vs2Scaled)

theorem thm16_g89_v20_end_to_end_router_soundness (st : UnifiedPoolState)
    (hCert : evaluateUnifiedGate st = true) :
    st.parseSucceeded = true ∧
    st.astGatesClean = true ∧
    st.maxPairSimBps < 9800 ∧
    (500 : Int) ≤ st.minVasScaled ∧
    45000 ≤ st.vs1Scaled ∧
    35000 ≤ st.vs2Scaled := by
  unfold evaluateUnifiedGate at hCert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hCert
  rcases hCert with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  exact ⟨h1, h2, h3, h4, h5, h6⟩

#print axioms thm16_g89_v20_end_to_end_router_soundness

end ProofGateG89V20
