set_option autoImplicit false

namespace ProofGateCoreV22

section EscapeModelsAndGates

inductive HypExpr where
  | var : Nat → HypExpr
  | lit : Nat → HypExpr
  | add : HypExpr → HypExpr → HypExpr
  | app : Nat → HypExpr → HypExpr
  | neq : HypExpr → HypExpr → HypExpr
  | negEq : HypExpr → HypExpr → HypExpr
  | notTrue : HypExpr
  | falseConst : HypExpr
  deriving DecidableEq, Repr

def isVacuousHyp : HypExpr → Bool
  | HypExpr.falseConst => true
  | HypExpr.notTrue => true
  | HypExpr.neq lhs rhs => decide (lhs = rhs)
  | HypExpr.negEq lhs rhs => decide (lhs = rhs)
  | _ => false

def leanE1Gate (h : HypExpr) : Bool :=
  !(isVacuousHyp h)

theorem thm01_e1_compound_self_ineq_rejected (e : HypExpr) :
    leanE1Gate (HypExpr.neq e e) = false := by
  simp [leanE1Gate, isVacuousHyp]

theorem thm02_e1_negated_true_and_neg_self_eq_rejected (e : HypExpr) :
    leanE1Gate HypExpr.notTrue = false ∧ leanE1Gate (HypExpr.negEq e e) = false := by
  simp [leanE1Gate, isVacuousHyp]

inductive ScopeFrame where
  | ns : Nat → ScopeFrame
  | sec : List Nat → ScopeFrame
  deriving DecidableEq, Repr

def fqnPrefix : List ScopeFrame → List Nat
  | [] => []
  | ScopeFrame.ns ident :: rest => fqnPrefix rest ++ [ident]
  | ScopeFrame.sec _ :: rest => fqnPrefix rest

def popScopeFrame (stack : List ScopeFrame) (isSec : Bool) (target : List Nat) :
    Option (List ScopeFrame) :=
  match stack, isSec, target with
  | ScopeFrame.sec raw :: rest, true, tgt =>
      if raw = tgt then some rest else none
  | ScopeFrame.ns ident :: rest, false, [single] =>
      if ident = single then some rest else none
  | _, _, _ => none

theorem thm03_e2_dotted_section_preserves_outer_ns
    (outerId : Nat) (rest : List ScopeFrame) (secParts : List Nat) :
    popScopeFrame (ScopeFrame.sec secParts :: ScopeFrame.ns outerId :: rest) true secParts =
      some (ScopeFrame.ns outerId :: rest) ∧
    fqnPrefix (ScopeFrame.sec secParts :: ScopeFrame.ns outerId :: rest) =
      fqnPrefix (ScopeFrame.ns outerId :: rest) := by
  simp [popScopeFrame, fqnPrefix]

theorem thm04_e2_section_end_cannot_pop_namespace
    (outerId : Nat) (rest : List ScopeFrame) (secParts : List Nat) :
    popScopeFrame (ScopeFrame.ns outerId :: rest) true secParts = none := by
  simp [popScopeFrame]

inductive DeclPrim where
  | kernelThm : Nat → DeclPrim
  | kernelDef : Nat → DeclPrim
  | primRawDeclInj : DeclPrim
  | primOpaqueInj : DeclPrim
  | primAdmitTactic : DeclPrim
  | primEnvInsert : DeclPrim
  deriving DecidableEq, Repr

def isForbiddenMetaprog : DeclPrim → Bool
  | DeclPrim.kernelThm _ => false
  | DeclPrim.kernelDef _ => false
  | DeclPrim.primRawDeclInj => true
  | DeclPrim.primOpaqueInj => true
  | DeclPrim.primAdmitTactic => true
  | DeclPrim.primEnvInsert => true

def containsMetaprog : List DeclPrim → Bool
  | [] => false
  | d :: ds => isForbiddenMetaprog d || containsMetaprog ds

def leanE3Gate (decls : List DeclPrim) : Bool :=
  !(containsMetaprog decls)

theorem thm05_e3_metaprog_primitives_rejected (rest : List DeclPrim) :
    leanE3Gate (DeclPrim.primOpaqueInj :: rest) = false ∧
    leanE3Gate (DeclPrim.primAdmitTactic :: rest) = false ∧
    leanE3Gate (DeclPrim.primEnvInsert :: rest) = false ∧
    leanE3Gate (DeclPrim.primRawDeclInj :: rest) = false := by
  simp [leanE3Gate, containsMetaprog, isForbiddenMetaprog]

theorem thm06_e3_gate_accepts_iff_no_metaprog (decls : List DeclPrim) :
    (leanE3Gate decls = true) ↔ (containsMetaprog decls = false) := by
  cases h : containsMetaprog decls <;> simp [leanE3Gate, h]

abbrev ConstEnv := List (Nat × Nat)

def lookupConst (varId : Nat) : ConstEnv → Option Nat
  | [] => none
  | (k, v) :: rest => if k = varId then some v else lookupConst varId rest

def removeBinding (varId : Nat) : ConstEnv → ConstEnv
  | [] => []
  | (k, v) :: rest =>
      if k = varId then removeBinding varId rest
      else (k, v) :: removeBinding varId rest

inductive FnStmt where
  | assignConst : Nat → Nat → FnStmt
  | allocRepeatVar : Nat → FnStmt
  | rangeLoopVar : Nat → FnStmt
  deriving DecidableEq, Repr

def checkFnStmts (limit : Nat) (env : ConstEnv) : List FnStmt → Bool
  | [] => true
  | FnStmt.assignConst k v :: rest =>
      checkFnStmts limit ((k, v) :: removeBinding k env) rest
  | FnStmt.allocRepeatVar k :: rest =>
      match lookupConst k env with
      | some n => decide (n ≤ limit) && checkFnStmts limit env rest
      | none => checkFnStmts limit env rest
  | FnStmt.rangeLoopVar k :: rest =>
      match lookupConst k env with
      | some n => decide (n ≤ limit) && checkFnStmts limit env rest
      | none => checkFnStmts limit env rest

theorem thm07_e4_intra_fn_const_bomb_rejected
    (limit varId boundVal : Nat) (env : ConstEnv) (tail : List FnStmt)
    (hgt : limit < boundVal) :
    checkFnStmts limit env (FnStmt.assignConst varId boundVal :: FnStmt.allocRepeatVar varId :: tail) = false ∧
    checkFnStmts limit env (FnStmt.assignConst varId boundVal :: FnStmt.rangeLoopVar varId :: tail) = false := by
  have hnotle : ¬ (boundVal ≤ limit) := by omega
  simp [checkFnStmts, lookupConst, hnotle]

theorem thm08_e4_remove_binding_clears_shadowed_param (paramId : Nat) (env : ConstEnv) :
    lookupConst paramId (removeBinding paramId env) = none := by
  induction env with
  | nil => rfl
  | cons hd tl ih =>
      cases hd with
      | mk k v =>
          by_cases hk : k = paramId
          · simp [removeBinding, hk, ih]
          · simp [removeBinding, hk, lookupConst, ih]

inductive SeqExpr where
  | base : Nat → SeqExpr
  | compFiltered : Nat → Nat → SeqExpr
  | mult : SeqExpr → Nat → SeqExpr
  | concat : SeqExpr → SeqExpr → SeqExpr
  deriving DecidableEq, Repr

def seqAllocLen : SeqExpr → Nat
  | SeqExpr.base k => k
  | SeqExpr.compFiltered _ total => total
  | SeqExpr.mult sub factor => seqAllocLen sub * factor
  | SeqExpr.concat a b => seqAllocLen a + seqAllocLen b

def actualMaterializedLen : SeqExpr → Nat
  | SeqExpr.base k => k
  | SeqExpr.compFiltered active total => if active ≤ total then active else total
  | SeqExpr.mult sub factor => actualMaterializedLen sub * factor
  | SeqExpr.concat a b => actualMaterializedLen a + actualMaterializedLen b

def astE5Gate (limit : Nat) (e : SeqExpr) : Bool :=
  decide (seqAllocLen e ≤ limit)

private theorem actual_le_seqAllocLen (e : SeqExpr) :
    actualMaterializedLen e ≤ seqAllocLen e := by
  induction e with
  | base k => exact Nat.le_refl k
  | compFiltered active total =>
      simp [actualMaterializedLen, seqAllocLen]
      split <;> omega
  | mult sub factor ih =>
      simp [actualMaterializedLen, seqAllocLen]
      exact Nat.mul_le_mul_right factor ih
  | concat a b iha ihb =>
      simp [actualMaterializedLen, seqAllocLen]
      omega

theorem thm09_e5_chained_and_comp_bombs_caught :
    seqAllocLen (SeqExpr.mult (SeqExpr.mult (SeqExpr.base 1) 1000) 1000) = 1000000 ∧
    astE5Gate 100000 (SeqExpr.mult (SeqExpr.mult (SeqExpr.base 1) 1000) 1000) = false ∧
    seqAllocLen (SeqExpr.mult (SeqExpr.compFiltered 5000 5000) 500) = 2500000 ∧
    astE5Gate 100000 (SeqExpr.mult (SeqExpr.compFiltered 5000 5000) 500) = false := by
  decide

theorem thm10_e5_envelope_soundness (limit : Nat) (e : SeqExpr)
    (hok : astE5Gate limit e = true) :
    actualMaterializedLen e ≤ limit := by
  have h1 : actualMaterializedLen e ≤ seqAllocLen e := actual_le_seqAllocLen e
  simp [astE5Gate] at hok
  omega

structure OracleFnDesc where
  posonlyCount : Nat
  argCount : Nat
  kwonlyCount : Nat
  loadedParamCount : Nat
  returnsUnpackedConst : Bool
  deriving DecidableEq, Repr

def totalParams (f : OracleFnDesc) : Nat :=
  f.posonlyCount + f.argCount + f.kwonlyCount

def isDeadParamConstantOracle (f : OracleFnDesc) : Bool :=
  decide (1 ≤ totalParams f) && (decide (f.loadedParamCount = 0) || f.returnsUnpackedConst)

def astE6OracleGate (f : OracleFnDesc) : Bool :=
  !(isDeadParamConstantOracle f)

def astE6ToBytesGate (limit byteLen : Nat) : Bool :=
  decide (byteLen ≤ limit)

theorem thm11_e6_tuple_unpack_and_poskw_dead_oracle_rejected
    (posc argc kwc loaded : Nat) (hparam : 1 ≤ posc + argc + kwc) :
    astE6OracleGate ⟨posc, argc, kwc, 0, false⟩ = false ∧
    astE6OracleGate ⟨posc, argc, kwc, loaded, true⟩ = false := by
  simp [astE6OracleGate, isDeadParamConstantOracle, totalParams, hparam]

theorem thm12_e6_to_bytes_bomb_rejected (limit byteLen : Nat) (hgt : limit < byteLen) :
    astE6ToBytesGate limit byteLen = false := by
  have hnotle : ¬ (byteLen ≤ limit) := by omega
  simp [astE6ToBytesGate, hnotle]

inductive PathSeg where
  | dot : PathSeg
  | dotdot : PathSeg
  | seg : Nat → PathSeg
  deriving DecidableEq, Repr

def canonicalizeRelSegs : List PathSeg → Option (List Nat)
  | [] => some []
  | PathSeg.dot :: rest => canonicalizeRelSegs rest
  | PathSeg.dotdot :: _ => none
  | PathSeg.seg s :: rest =>
      match canonicalizeRelSegs rest with
      | some tail => some (s :: tail)
      | none => none

def insertCanonSubject (k : List Nat) (acc : List (List Nat)) : List (List Nat) :=
  if decide (k ∈ acc) then acc else k :: acc

theorem thm13_e7_dot_prefix_canonicalizes_without_double_count (artifactId : Nat) :
    canonicalizeRelSegs [PathSeg.dot, PathSeg.seg artifactId] = some [artifactId] ∧
    canonicalizeRelSegs [PathSeg.seg artifactId] = some [artifactId] ∧
    (insertCanonSubject [artifactId] (insertCanonSubject [artifactId] [])).length = 1 := by
  simp [canonicalizeRelSegs, insertCanonSubject]

theorem thm14_e7_any_dotdot_segment_rejected (pre suf : List PathSeg) :
    canonicalizeRelSegs (pre ++ PathSeg.dotdot :: suf) = none := by
  induction pre with
  | nil => simp [canonicalizeRelSegs]
  | cons hd tl ih =>
      cases hd with
      | dot => simp [canonicalizeRelSegs, ih]
      | dotdot => simp [canonicalizeRelSegs]
      | seg s => simp [canonicalizeRelSegs, ih]

def verifySlsaSubjects (actual expected : List (List Nat × Nat)) : Bool :=
  match expected with
  | [] => false
  | _ :: _ => expected.all (fun item => decide (item ∈ actual))

theorem thm15_e8_empty_expected_rejected_and_sound
    (actual expected : List (List Nat × Nat)) :
    verifySlsaSubjects actual [] = false ∧
    (verifySlsaSubjects actual expected = true → expected ≠ []) := by
  constructor
  · rfl
  · intro hok hemp
    subst hemp
    simp [verifySlsaSubjects] at hok

inductive SarifInputKind where
  | relPosix : Bool → SarifInputKind
  | winDrivePath : Bool → SarifInputKind
  | rfc3986Scheme : Bool → SarifInputKind
  deriving DecidableEq, Repr

def sarifUriGate : SarifInputKind → Bool
  | SarifInputKind.relPosix hasDotDot => !hasDotDot
  | SarifInputKind.winDrivePath hasDotDot => !hasDotDot
  | SarifInputKind.rfc3986Scheme _ => false

theorem thm16_e9_rfc3986_schemes_rejected_win_drive_preserved (hasSlashSlash : Bool) :
    sarifUriGate (SarifInputKind.rfc3986Scheme hasSlashSlash) = false ∧
    sarifUriGate (SarifInputKind.winDrivePath false) = true ∧
    sarifUriGate (SarifInputKind.winDrivePath true) = false := by
  simp [sarifUriGate]

structure CodeObjAudit where
  coNamesCount : Nat
  callNodeCount : Nat
  attrNodeCount : Nat
  importNodeCount : Nat
  deriving DecidableEq, Repr

def pureAstZeroCallGate (c : CodeObjAudit) : Bool :=
  decide (c.coNamesCount = 0) &&
  decide (c.callNodeCount = 0) &&
  decide (c.attrNodeCount = 0) &&
  decide (c.importNodeCount = 0)

theorem thm17_pure_ast_co_names_zero_call_invariant (c : CodeObjAudit) :
    pureAstZeroCallGate c = true ↔
      (c.coNamesCount = 0 ∧ c.callNodeCount = 0 ∧ c.attrNodeCount = 0 ∧ c.importNodeCount = 0) := by
  simp [pureAstZeroCallGate, and_assoc]

structure RingVec where
  r1 : Bool
  r2 : Bool
  r3 : Bool
  r4 : Bool
  r5 : Bool
  r6 : Bool
  deriving DecidableEq, Repr

def b2n (b : Bool) : Nat := if b then 1 else 0

def bor6 (x y : RingVec) : RingVec :=
  ⟨x.r1 || y.r1, x.r2 || y.r2, x.r3 || y.r3, x.r4 || y.r4, x.r5 || y.r5, x.r6 || y.r6⟩

def band6 (x y : RingVec) : RingVec :=
  ⟨x.r1 && y.r1, x.r2 && y.r2, x.r3 && y.r3, x.r4 && y.r4, x.r5 && y.r5, x.r6 && y.r6⟩

def all6 (x : RingVec) : Bool :=
  x.r1 && x.r2 && x.r3 && x.r4 && x.r5 && x.r6

def phi6 (x : RingVec) : Nat :=
  let a1 := b2n x.r1
  let a2 := b2n x.r2
  let a3 := b2n x.r3
  let a4 := b2n x.r4
  let a5 := b2n x.r5
  let a6 := b2n x.r6
  let lin := 2 * a1 + 3 * a2 + 4 * a3 + 5 * a4 + 4 * a5 + 3 * a6
  let pairs :=
    a1 * (a2 + a3 + a4 + a5 + a6) +
    a2 * (a3 + a4 + a5 + a6) +
    a3 * (a4 + a5 + a6) +
    a4 * (a5 + a6) +
    a5 * a6
  let conj := a1 * a2 * a3 * a4 * a5 * a6
  lin + pairs + 6 * conj

theorem thm18_six_ring_potential_supermodular (x y : RingVec) :
    phi6 x + phi6 y ≤ phi6 (bor6 x y) + phi6 (band6 x y) := by
  cases x with
  | mk x1 x2 x3 x4 x5 x6 =>
    cases y with
    | mk y1 y2 y3 y4 y5 y6 =>
      cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> cases x6 <;>
      cases y1 <;> cases y2 <;> cases y3 <;> cases y4 <;> cases y5 <;> cases y6 <;>
      decide

theorem thm19_six_ring_exact_acceptance_and_gap (x : RingVec) :
    (decide (phi6 x = 42) = all6 x) ∧ (all6 x = false → phi6 x ≤ 29) := by
  cases x with
  | mk x1 x2 x3 x4 x5 x6 =>
    cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> cases x6 <;>
    decide

def schurWeightedQuadForm3 (w1 w2 w3 : Int) : Int :=
  (w1 + w2 + w3) * (w1 + w2 + w3)

def schurExpandedQuadForm3 (w1 w2 w3 : Int) : Int :=
  (w1 * w1 + w2 * w2 + w3 * w3) + (w1 * w2 + w2 * w1) + (w1 * w3 + w3 * w1) + (w2 * w3 + w3 * w2)

private theorem expand_sq3 (w1 w2 w3 : Int) :
    schurWeightedQuadForm3 w1 w2 w3 = schurExpandedQuadForm3 w1 w2 w3 := by
  unfold schurWeightedQuadForm3 schurExpandedQuadForm3
  simp only [Int.add_mul, Int.mul_add]
  omega

private theorem int_sq_nonneg (z : Int) : 0 ≤ z * z := by
  by_cases hz : 0 ≤ z
  · exact Int.mul_nonneg hz hz
  · have hneg : 0 ≤ -z := by omega
    have hsq : (-z) * (-z) = z * z := by
      simp [Int.neg_mul, Int.mul_neg]
    rw [← hsq]
    exact Int.mul_nonneg hneg hneg

def vendiVs2AtLeastThree (n frobSqScaled scaleSq : Nat) : Bool :=
  decide (0 < scaleSq) && decide (3 * frobSqScaled ≤ n * n * scaleSq)

theorem thm20_schur_psd_and_vendi_vs2_gate_soundness
    (u1 u2 u3 v1 v2 v3 x1 x2 x3 : Int) :
    schurExpandedQuadForm3 (u1 * v1 * x1) (u2 * v2 * x2) (u3 * v3 * x3) =
      schurWeightedQuadForm3 (u1 * v1 * x1) (u2 * v2 * x2) (u3 * v3 * x3) ∧
    0 ≤ schurExpandedQuadForm3 (u1 * v1 * x1) (u2 * v2 * x2) (u3 * v3 * x3) ∧
    vendiVs2AtLeastThree 9 91594 10000 = true ∧
    vendiVs2AtLeastThree 9 810000 10000 = false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (expand_sq3 (u1 * v1 * x1) (u2 * v2 * x2) (u3 * v3 * x3)).symm
  · rw [← expand_sq3 (u1 * v1 * x1) (u2 * v2 * x2) (u3 * v3 * x3)]
    unfold schurWeightedQuadForm3
    exact int_sq_nonneg (u1 * v1 * x1 + u2 * v2 * x2 + u3 * v3 * x3)
  · decide
  · decide

end EscapeModelsAndGates

end ProofGateCoreV22

#print axioms ProofGateCoreV22.thm01_e1_compound_self_ineq_rejected
#print axioms ProofGateCoreV22.thm02_e1_negated_true_and_neg_self_eq_rejected
#print axioms ProofGateCoreV22.thm03_e2_dotted_section_preserves_outer_ns
#print axioms ProofGateCoreV22.thm04_e2_section_end_cannot_pop_namespace
#print axioms ProofGateCoreV22.thm05_e3_metaprog_primitives_rejected
#print axioms ProofGateCoreV22.thm06_e3_gate_accepts_iff_no_metaprog
#print axioms ProofGateCoreV22.thm07_e4_intra_fn_const_bomb_rejected
#print axioms ProofGateCoreV22.thm08_e4_remove_binding_clears_shadowed_param
#print axioms ProofGateCoreV22.thm09_e5_chained_and_comp_bombs_caught
#print axioms ProofGateCoreV22.thm10_e5_envelope_soundness
#print axioms ProofGateCoreV22.thm11_e6_tuple_unpack_and_poskw_dead_oracle_rejected
#print axioms ProofGateCoreV22.thm12_e6_to_bytes_bomb_rejected
#print axioms ProofGateCoreV22.thm13_e7_dot_prefix_canonicalizes_without_double_count
#print axioms ProofGateCoreV22.thm14_e7_any_dotdot_segment_rejected
#print axioms ProofGateCoreV22.thm15_e8_empty_expected_rejected_and_sound
#print axioms ProofGateCoreV22.thm16_e9_rfc3986_schemes_rejected_win_drive_preserved
#print axioms ProofGateCoreV22.thm17_pure_ast_co_names_zero_call_invariant
#print axioms ProofGateCoreV22.thm18_six_ring_potential_supermodular
#print axioms ProofGateCoreV22.thm19_six_ring_exact_acceptance_and_gap
#print axioms ProofGateCoreV22.thm20_schur_psd_and_vendi_vs2_gate_soundness
