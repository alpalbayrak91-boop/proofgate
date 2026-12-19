-- SPDX-FileCopyrightText: 2026 AlpLab Research
-- SPDX-License-Identifier: MIT
-- ProofGate v8.5 Unified MetaM + Conjunctive/Negation/Arithmetic Constraint + INV-10b Extern/ImplementedBy Soundness
-- Paket: KOTA-K3-parska97-202611281450 (KONU-3-LEAN4-META-DENETIM)
-- Refs: BLG-81F11F44, BLG-D4A9869E, BLG-2FF06701, ProofGateV84UnifiedMetaInv10FreshSoundness.lean
-- Pure Lean 4 Core + Meta (0 Mathlib, 0 sorry, warningAsError=true, KURAL-3 chr(36)=0).

import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Lean.Meta.WHNF
import Lean.Meta.InferType

set_option warningAsError true

open Lean Elab Command Meta

namespace PG85UnifiedAudit

inductive BinderRole where
  | forallParam
  | defParam
  | innerForall
  | innerLam
  | letLocal
  deriving BEq, Repr

inductive AuditFinding where
  | rejectEqPinnedClass (clsName : Name)
  | rejectSpecFuelExhausted (declName : Name)
  | rejectMissingDecl (declName : Name)
  | rejectSorryAxiom (declName : Name)
  | rejectCompilerTrust (axName : Name)
  | rejectCustomAxiom (axName : Name)
  | rejectExternOrImplBy (declName : Name)
  | rejectFreshReplayFailed (reason : Name)
  deriving BEq, Repr, Inhabited

inductive ConstraintBinding where
  | fvarEq (fid : FVarId) (rhs : Expr)
  deriving BEq

def allowedAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

def isOuterRole (roles : List (FVarId × BinderRole)) (fid : FVarId) : Bool :=
  match roles.find? (fun p => p.1 == fid) with
  | some (_, .forallParam) | some (_, .defParam) | some (_, .letLocal) => true
  | _ => false

def isStrictOuterParam (roles : List (FVarId × BinderRole)) (fid : FVarId) : Bool :=
  match roles.find? (fun p => p.1 == fid) with
  | some (_, .forallParam) | some (_, .defParam) => true
  | _ => false

def whnfAll (e : Expr) : MetaM Expr :=
  withTransparency .all (whnf e)

def isLocalDecl (env : Environment) (nm : Name) : Bool :=
  env.constants.map₂.contains nm

def isClassProjectionFn (env : Environment) (nm : Name) : Bool :=
  match env.getProjectionFnInfo? nm with
  | some pi => pi.fromClass
  | none => false

def getClassHeadNameAux (env : Environment) : Nat → Expr → MetaM (Option Name)
  | 0, _ => return none
  | fuel + 1, ty => do
    let tyW ← whnfAll ty
    match tyW with
    | .forallE n dom body bi =>
      withLocalDecl n bi dom fun fvar =>
        getClassHeadNameAux env fuel (body.instantiate1 fvar)
    | _ =>
      match tyW.getAppFn with
      | .const nm _ => if Lean.isClass env nm then return some nm else return none
      | _ => return none

def getClassHeadName (env : Environment) (ty : Expr) : MetaM (Option Name) :=
  getClassHeadNameAux env 32 ty

partial def isNonPropTypeSort (ty : Expr) : MetaM Bool := do
  let tyW ← whnfAll ty
  match tyW with
  | .sort u => return !u.isZero
  | .forallE n d b bi =>
    withLocalDecl n bi d fun fvar =>
      isNonPropTypeSort (b.instantiate1 fvar)
  | _ => return false

def getNatLitValAux : Nat → Expr → MetaM (Option Nat)
  | 0, _ => return none
  | fuel + 1, e => do
    let eW ← whnfAll e
    match eW with
    | .lit (.natVal k) => return some k
    | .const nm _ => if nm == ``Nat.zero then return some 0 else return none
    | .app (.const nm _) a =>
      if nm == ``Nat.succ then
        match (← getNatLitValAux fuel a) with
        | some k => return some (k + 1)
        | none => return none
      else return none
    | _ => return none

def isZeroNatExpr (e : Expr) : MetaM Bool := do
  match (← getNatLitValAux 16 e) with
  | some 0 => return true
  | _ => return false

def isOneNatExpr (e : Expr) : MetaM Bool := do
  match (← getNatLitValAux 16 e) with
  | some 1 => return true
  | _ => return false

def isPosNatExpr (e : Expr) : MetaM Bool := do
  match (← getNatLitValAux 16 e) with
  | some k => return k > 0
  | _ => return false

def isBoolTrueExpr (e : Expr) : MetaM Bool := do
  let eW ← whnfAll e
  match eW with
  | .const nm _ => return nm == ``Bool.true
  | _ => return false

def isPropTrueExpr (e : Expr) : MetaM Bool := do
  let eW ← whnfAll e
  match eW with
  | .const nm _ => return nm == ``True
  | _ => return false

def containsOuterParam (roles : List (FVarId × BinderRole)) : Nat → Expr → MetaM Bool
  | 0, _ => return false
  | fuel + 1, e => do
    let eW ← whnfAll e
    match eW with
    | .fvar fid => return isStrictOuterParam roles fid
    | .app _ _ =>
      for arg in eW.getAppArgs do
        if (← containsOuterParam roles fuel arg) then return true
      return false
    | _ => return false

def classIsConcreteAfterSubst (env : Environment) (roles : List (FVarId × BinderRole))
    (ty : Expr) : MetaM (Bool × Option Name) := do
  let clsNm ← getClassHeadName env ty
  match clsNm with
  | none => return (false, none)
  | some nm =>
    if nm == ``Decidable || nm == ``DecidableEq || nm == ``DecidablePred || nm == ``DecidableRel then
      return (false, some nm)
    let tyW ← whnfAll ty
    let args := tyW.getAppArgs
    if args.isEmpty then return (true, some nm)
    for arg in args do
      if (← containsOuterParam roles 32 arg) then
        return (false, some nm)
    return (true, some nm)

def applyConstraintsSinglePass (cs : List ConstraintBinding) (e : Expr) : Expr :=
  cs.foldl (fun acc b =>
    match b with
    | .fvarEq fid rhs => acc.replaceFVarId fid rhs) e

def propagateGroundEqs : Nat → List ConstraintBinding → List ConstraintBinding
  | 0, cs => cs
  | fuel + 1, cs =>
    let ground := cs.filter (fun b => match b with | .fvarEq _ rhs => !rhs.isFVar)
    let derived := cs.filterMap (fun b =>
      match b with
      | .fvarEq fid (.fvar fid2) =>
        match ground.find? (fun g => match g with | .fvarEq gfid _ => gfid == fid2) with
        | some (.fvarEq _ rhs) =>
          if ground.any (fun g => match g with | .fvarEq gfid _ => gfid == fid) then none
          else some (.fvarEq fid rhs)
        | none => none
      | _ => none)
    if derived.isEmpty then cs
    else propagateGroundEqs fuel (derived ++ cs)

def applyConstraintsFixpoint (cs : List ConstraintBinding) (e : Expr) : Expr :=
  let closed := propagateGroundEqs (cs.length + 2) cs
  let ground := closed.filter (fun b => match b with | .fvarEq _ rhs => !rhs.isFVar)
  applyConstraintsSinglePass ground e

def checkClassBindersWith (applyFn : List ConstraintBinding → Expr → Expr)
    (env : Environment) (roles : List (FVarId × BinderRole))
    (cs : List ConstraintBinding) (classBinders : List Expr) : MetaM (List AuditFinding) := do
  if cs.isEmpty then return []
  let mut out : List AuditFinding := []
  for dom in classBinders do
    let domSub := applyFn cs dom
    if domSub != dom then
      let (isConc, clsOpt) ← classIsConcreteAfterSubst env roles domSub
      if isConc then
        out := out ++ [.rejectEqPinnedClass (clsOpt.getD `eq_pinned_class)]
  return out

-- Baseline PG84 constraint extractor (exact mirror of ProofGateV84UnifiedMetaInv10FreshSoundness.lean)
partial def extractCsPG84 (roles : List (FVarId × BinderRole)) : Nat → Expr → MetaM (List ConstraintBinding)
  | 0, _ => return []
  | fuel + 1, dom => do
    let raw := dom.consumeMData
    let rawFn := raw.getAppFn
    let rawArgs := raw.getAppArgs
    if rawFn.isConstOf ``LE.le && rawArgs.size >= 4 then
      if (← isZeroNatExpr rawArgs[3]!) then
        return (← extractCsPG84 roles fuel (← mkEq rawArgs[2]! (Expr.lit (.natVal 0))))
    if rawFn.isConstOf ``Nat.le && rawArgs.size == 2 then
      if (← isZeroNatExpr rawArgs[1]!) then
        return (← extractCsPG84 roles fuel (← mkEq rawArgs[0]! (Expr.lit (.natVal 0))))
    if rawFn.isConstOf ``LT.lt && rawArgs.size >= 4 then
      if (← isOneNatExpr rawArgs[3]!) then
        return (← extractCsPG84 roles fuel (← mkEq rawArgs[2]! (Expr.lit (.natVal 0))))
    if rawFn.isConstOf ``Nat.lt && rawArgs.size == 2 then
      if (← isOneNatExpr rawArgs[1]!) then
        return (← extractCsPG84 roles fuel (← mkEq rawArgs[0]! (Expr.lit (.natVal 0))))
    if rawFn.isConstOf ``Eq && rawArgs.size == 3 then
      let lhs := rawArgs[1]!.consumeMData
      let rhs := rawArgs[2]!.consumeMData
      if (← isBoolTrueExpr rhs) then
        let lFn := lhs.getAppFn
        let lArgs := lhs.getAppArgs
        if lFn.isConstOf ``BEq.beq && lArgs.size >= 4 then
          if (← isZeroNatExpr lArgs[3]!) then
            return (← extractCsPG84 roles fuel (← mkEq lArgs[2]! (Expr.lit (.natVal 0))))
          if (← isZeroNatExpr lArgs[2]!) then
            return (← extractCsPG84 roles fuel (← mkEq lArgs[3]! (Expr.lit (.natVal 0))))
        if lFn.isConstOf ``Nat.ble && lArgs.size == 2 then
          if (← isZeroNatExpr lArgs[1]!) then
            return (← extractCsPG84 roles fuel (← mkEq lArgs[0]! (Expr.lit (.natVal 0))))
      let rhsZero ← isZeroNatExpr rhs
      let lhsZero ← isZeroNatExpr lhs
      if rhsZero || lhsZero then
        let exprSide := if rhsZero then lhs else rhs
        let zFn := exprSide.getAppFn
        let zArgs := exprSide.getAppArgs
        if zFn.isConstOf ``HAdd.hAdd && zArgs.size >= 6 then
          let c1 ← extractCsPG84 roles fuel (← mkEq zArgs[4]! (Expr.lit (.natVal 0)))
          let c2 ← extractCsPG84 roles fuel (← mkEq zArgs[5]! (Expr.lit (.natVal 0)))
          return c1 ++ c2
        else if zFn.isConstOf ``Nat.add && zArgs.size == 2 then
          let c1 ← extractCsPG84 roles fuel (← mkEq zArgs[0]! (Expr.lit (.natVal 0)))
          let c2 ← extractCsPG84 roles fuel (← mkEq zArgs[1]! (Expr.lit (.natVal 0)))
          return c1 ++ c2
        else if zFn.isConstOf ``HPow.hPow && zArgs.size >= 6 then
          if (← isPosNatExpr zArgs[5]!) then
            return (← extractCsPG84 roles fuel (← mkEq zArgs[4]! (Expr.lit (.natVal 0))))
        else if zFn.isConstOf ``Nat.pow && zArgs.size == 2 then
          if (← isPosNatExpr zArgs[1]!) then
            return (← extractCsPG84 roles fuel (← mkEq zArgs[0]! (Expr.lit (.natVal 0))))
        else if zFn.isConstOf ``Max.max && zArgs.size >= 4 then
          let c1 ← extractCsPG84 roles fuel (← mkEq zArgs[2]! (Expr.lit (.natVal 0)))
          let c2 ← extractCsPG84 roles fuel (← mkEq zArgs[3]! (Expr.lit (.natVal 0)))
          return c1 ++ c2
        else if zFn.isConstOf ``Nat.max && zArgs.size == 2 then
          let c1 ← extractCsPG84 roles fuel (← mkEq zArgs[0]! (Expr.lit (.natVal 0)))
          let c2 ← extractCsPG84 roles fuel (← mkEq zArgs[1]! (Expr.lit (.natVal 0)))
          return c1 ++ c2
        else if zFn.isConstOf ``HMul.hMul && zArgs.size >= 6 then
          if zArgs[4]! == zArgs[5]! then
            return (← extractCsPG84 roles fuel (← mkEq zArgs[4]! (Expr.lit (.natVal 0))))
        else if zFn.isConstOf ``HOr.hOr && zArgs.size >= 6 then
          let c1 ← extractCsPG84 roles fuel (← mkEq zArgs[4]! (Expr.lit (.natVal 0)))
          let c2 ← extractCsPG84 roles fuel (← mkEq zArgs[5]! (Expr.lit (.natVal 0)))
          return c1 ++ c2
        else if zFn.isConstOf ``Nat.gcd && zArgs.size == 2 then
          let c1 ← extractCsPG84 roles fuel (← mkEq zArgs[0]! (Expr.lit (.natVal 0)))
          let c2 ← extractCsPG84 roles fuel (← mkEq zArgs[1]! (Expr.lit (.natVal 0)))
          return c1 ++ c2
      else
        let lFn := lhs.getAppFn
        let lArgs := lhs.getAppArgs
        if lFn.isConstOf ``HAdd.hAdd && lArgs.size >= 6 then
          if lArgs[4]! == rhs then
            return (← extractCsPG84 roles fuel (← mkEq lArgs[5]! (Expr.lit (.natVal 0))))
          if lArgs[5]! == rhs then
            return (← extractCsPG84 roles fuel (← mkEq lArgs[4]! (Expr.lit (.natVal 0))))
    let domW ← whnfAll raw
    match domW with
    | .forallE _ d (.const ``False _) _ =>
      let dW ← whnfAll d
      match dW with
      | .fvar fid =>
        if isOuterRole roles fid then
          let dTy ← inferType dW
          if (← isNonPropTypeSort dTy) then
            return [.fvarEq fid (Expr.const ``Empty [])]
        return []
      | _ => return []
    | _ =>
      let fn := domW.getAppFn
      let args := domW.getAppArgs
      match fn with
      | .const nm _ =>
        if nm == ``Eq && args.size == 3 then
          let lW ← whnfAll args[1]!
          let rW ← whnfAll args[2]!
          match lW, rW with
          | .fvar fid1, .fvar fid2 =>
            if fid1 == fid2 then return []
            else
              let mut out : List ConstraintBinding := []
              if isOuterRole roles fid1 then out := out ++ [.fvarEq fid1 rW]
              if isOuterRole roles fid2 then out := out ++ [.fvarEq fid2 lW]
              return out
          | .fvar fid, other =>
            if isOuterRole roles fid && !other.containsFVar fid then return [.fvarEq fid other]
            else return []
          | other, .fvar fid =>
            if isOuterRole roles fid && !other.containsFVar fid then return [.fvarEq fid other]
            else return []
          | _, _ => return []
        else return []
      | _ => return []

-- Hardened PG85 constraint extractor (closes all 10 live PG84 escapes e01..e10)
partial def extractCsPG85 (roles : List (FVarId × BinderRole)) : Nat → Expr → MetaM (List ConstraintBinding)
  | 0, _ => return []
  | fuel + 1, dom => do
    let raw := dom.consumeMData
    let rawFn := raw.getAppFn
    let rawArgs := raw.getAppArgs
    -- Closes PLift / ULift single-field wrappers
    if (rawFn.isConstOf ``PLift || rawFn.isConstOf ``ULift) && rawArgs.size == 1 then
      return (← extractCsPG85 roles fuel rawArgs[0]!)
    -- Closes Exists / Subtype / PSigma / Sigma dependent wrapper recursion
    if (rawFn.isConstOf ``Exists || rawFn.isConstOf ``Subtype ||
        rawFn.isConstOf ``PSigma || rawFn.isConstOf ``Sigma) && rawArgs.size == 2 then
      return (← withLocalDecl `_ .default rawArgs[0]! fun fvar => do
        let applied := (mkApp rawArgs[1]!.consumeMData fvar).headBeta
        let innerCs ← extractCsPG85 roles fuel applied
        return innerCs.filter fun
          | .fvarEq fid rhs => fid != fvar.fvarId! && !rhs.containsFVar fvar.fvarId!)
    -- Closes e03 + PProd / Prod conjunctive wrapper recursion
    if (rawFn.isConstOf ``And || rawFn.isConstOf ``PProd || rawFn.isConstOf ``Prod) && rawArgs.size == 2 then
      let c1 ← extractCsPG85 roles fuel rawArgs[0]!
      let c2 ← extractCsPG85 roles fuel rawArgs[1]!
      return c1 ++ c2
    -- Closes Or with False on either side (False ∨ P / P ∨ False)
    if rawFn.isConstOf ``Or && rawArgs.size == 2 then
      let lW ← whnfAll rawArgs[0]!
      let rW ← whnfAll rawArgs[1]!
      if lW.isConstOf ``False then
        return (← extractCsPG85 roles fuel rawArgs[1]!)
      if rW.isConstOf ``False then
        return (← extractCsPG85 roles fuel rawArgs[0]!)
    -- Closes e04 + Iff with True or False on either side
    if rawFn.isConstOf ``Iff && rawArgs.size == 2 then
      if (← isPropTrueExpr rawArgs[1]!) then
        return (← extractCsPG85 roles fuel rawArgs[0]!)
      if (← isPropTrueExpr rawArgs[0]!) then
        return (← extractCsPG85 roles fuel rawArgs[1]!)
      let lW ← whnfAll rawArgs[0]!
      let rW ← whnfAll rawArgs[1]!
      if rW.isConstOf ``False then
        return (← extractCsPG85 roles fuel (mkForall `_ .default rawArgs[0]! (Expr.const ``False [])))
      if lW.isConstOf ``False then
        return (← extractCsPG85 roles fuel (mkForall `_ .default rawArgs[1]! (Expr.const ``False [])))
    -- Closes e05: double negation Not (Not P) or Not (Ne a b)
    if rawFn.isConstOf ``Not && rawArgs.size == 1 then
      let inner := rawArgs[0]!.consumeMData
      let iFn := inner.getAppFn
      let iArgs := inner.getAppArgs
      if iFn.isConstOf ``Ne && iArgs.size == 3 then
        return (← extractCsPG85 roles fuel (← mkEq iArgs[1]! iArgs[2]!))
      if iFn.isConstOf ``Not && iArgs.size == 1 then
        return (← extractCsPG85 roles fuel iArgs[0]!)
    -- Closes e10: LE.le with additive cancellation (n + k <= k or k + n <= k) in addition to n <= 0
    if rawFn.isConstOf ``LE.le && rawArgs.size >= 4 then
      let lhsLe := rawArgs[2]!.consumeMData
      let rhsLe := rawArgs[3]!.consumeMData
      if (← isZeroNatExpr rhsLe) then
        return (← extractCsPG85 roles fuel (← mkEq lhsLe (Expr.lit (.natVal 0))))
      let lFn := lhsLe.getAppFn
      let lArgs := lhsLe.getAppArgs
      if lFn.isConstOf ``HAdd.hAdd && lArgs.size >= 6 then
        if lArgs[4]! == rhsLe then
          return (← extractCsPG85 roles fuel (← mkEq lArgs[5]! (Expr.lit (.natVal 0))))
        if lArgs[5]! == rhsLe then
          return (← extractCsPG85 roles fuel (← mkEq lArgs[4]! (Expr.lit (.natVal 0))))
    if rawFn.isConstOf ``Nat.le && rawArgs.size == 2 then
      let lhsLe := rawArgs[0]!.consumeMData
      let rhsLe := rawArgs[1]!.consumeMData
      if (← isZeroNatExpr rhsLe) then
        return (← extractCsPG85 roles fuel (← mkEq lhsLe (Expr.lit (.natVal 0))))
      let lFn := lhsLe.getAppFn
      let lArgs := lhsLe.getAppArgs
      if lFn.isConstOf ``Nat.add && lArgs.size == 2 then
        if lArgs[0]! == rhsLe then
          return (← extractCsPG85 roles fuel (← mkEq lArgs[1]! (Expr.lit (.natVal 0))))
        if lArgs[1]! == rhsLe then
          return (← extractCsPG85 roles fuel (← mkEq lArgs[0]! (Expr.lit (.natVal 0))))
    if rawFn.isConstOf ``LT.lt && rawArgs.size >= 4 then
      if (← isOneNatExpr rawArgs[3]!) then
        return (← extractCsPG85 roles fuel (← mkEq rawArgs[2]! (Expr.lit (.natVal 0))))
    if rawFn.isConstOf ``Nat.lt && rawArgs.size == 2 then
      if (← isOneNatExpr rawArgs[1]!) then
        return (← extractCsPG85 roles fuel (← mkEq rawArgs[0]! (Expr.lit (.natVal 0))))
    if rawFn.isConstOf ``Eq && rawArgs.size == 3 then
      let lhs := rawArgs[1]!.consumeMData
      let rhs := rawArgs[2]!.consumeMData
      -- Closes e01 & e02: symmetric Bool.true check + Nat.beq support
      let rhsTrue ← isBoolTrueExpr rhs
      let lhsTrue ← isBoolTrueExpr lhs
      if rhsTrue || lhsTrue then
        let bExpr := if rhsTrue then lhs else rhs
        let bFn := bExpr.getAppFn
        let bArgs := bExpr.getAppArgs
        if bFn.isConstOf ``BEq.beq && bArgs.size >= 4 then
          if (← isZeroNatExpr bArgs[3]!) then
            return (← extractCsPG85 roles fuel (← mkEq bArgs[2]! (Expr.lit (.natVal 0))))
          if (← isZeroNatExpr bArgs[2]!) then
            return (← extractCsPG85 roles fuel (← mkEq bArgs[3]! (Expr.lit (.natVal 0))))
        if bFn.isConstOf ``Nat.beq && bArgs.size == 2 then
          if (← isZeroNatExpr bArgs[1]!) then
            return (← extractCsPG85 roles fuel (← mkEq bArgs[0]! (Expr.lit (.natVal 0))))
          if (← isZeroNatExpr bArgs[0]!) then
            return (← extractCsPG85 roles fuel (← mkEq bArgs[1]! (Expr.lit (.natVal 0))))
        if bFn.isConstOf ``Nat.ble && bArgs.size == 2 then
          if (← isZeroNatExpr bArgs[1]!) then
            return (← extractCsPG85 roles fuel (← mkEq bArgs[0]! (Expr.lit (.natVal 0))))
      let rhsZero ← isZeroNatExpr rhs
      let lhsZero ← isZeroNatExpr lhs
      if rhsZero || lhsZero then
        let exprSide := if rhsZero then lhs else rhs
        let zFn := exprSide.getAppFn
        let zArgs := exprSide.getAppArgs
        if zFn.isConstOf ``HAdd.hAdd && zArgs.size >= 6 then
          let c1 ← extractCsPG85 roles fuel (← mkEq zArgs[4]! (Expr.lit (.natVal 0)))
          let c2 ← extractCsPG85 roles fuel (← mkEq zArgs[5]! (Expr.lit (.natVal 0)))
          return c1 ++ c2
        else if zFn.isConstOf ``Nat.add && zArgs.size == 2 then
          let c1 ← extractCsPG85 roles fuel (← mkEq zArgs[0]! (Expr.lit (.natVal 0)))
          let c2 ← extractCsPG85 roles fuel (← mkEq zArgs[1]! (Expr.lit (.natVal 0)))
          return c1 ++ c2
        else if zFn.isConstOf ``HPow.hPow && zArgs.size >= 6 then
          if (← isPosNatExpr zArgs[5]!) then
            return (← extractCsPG85 roles fuel (← mkEq zArgs[4]! (Expr.lit (.natVal 0))))
        else if zFn.isConstOf ``Nat.pow && zArgs.size == 2 then
          if (← isPosNatExpr zArgs[1]!) then
            return (← extractCsPG85 roles fuel (← mkEq zArgs[0]! (Expr.lit (.natVal 0))))
        else if zFn.isConstOf ``Max.max && zArgs.size >= 4 then
          let c1 ← extractCsPG85 roles fuel (← mkEq zArgs[2]! (Expr.lit (.natVal 0)))
          let c2 ← extractCsPG85 roles fuel (← mkEq zArgs[3]! (Expr.lit (.natVal 0)))
          return c1 ++ c2
        else if zFn.isConstOf ``Nat.max && zArgs.size == 2 then
          let c1 ← extractCsPG85 roles fuel (← mkEq zArgs[0]! (Expr.lit (.natVal 0)))
          let c2 ← extractCsPG85 roles fuel (← mkEq zArgs[1]! (Expr.lit (.natVal 0)))
          return c1 ++ c2
        -- Closes e09: idempotent min n n = 0
        else if zFn.isConstOf ``Min.min && zArgs.size >= 4 then
          if zArgs[2]! == zArgs[3]! then
            return (← extractCsPG85 roles fuel (← mkEq zArgs[2]! (Expr.lit (.natVal 0))))
        else if zFn.isConstOf ``Nat.min && zArgs.size == 2 then
          if zArgs[0]! == zArgs[1]! then
            return (← extractCsPG85 roles fuel (← mkEq zArgs[0]! (Expr.lit (.natVal 0))))
        -- Closes e07: positive constant factor k * n = 0 or n * k = 0 as well as n * n = 0
        else if zFn.isConstOf ``HMul.hMul && zArgs.size >= 6 then
          if zArgs[4]! == zArgs[5]! then
            return (← extractCsPG85 roles fuel (← mkEq zArgs[4]! (Expr.lit (.natVal 0))))
          if (← isPosNatExpr zArgs[4]!) then
            return (← extractCsPG85 roles fuel (← mkEq zArgs[5]! (Expr.lit (.natVal 0))))
          if (← isPosNatExpr zArgs[5]!) then
            return (← extractCsPG85 roles fuel (← mkEq zArgs[4]! (Expr.lit (.natVal 0))))
        else if zFn.isConstOf ``Nat.mul && zArgs.size == 2 then
          if zArgs[0]! == zArgs[1]! then
            return (← extractCsPG85 roles fuel (← mkEq zArgs[0]! (Expr.lit (.natVal 0))))
          if (← isPosNatExpr zArgs[0]!) then
            return (← extractCsPG85 roles fuel (← mkEq zArgs[1]! (Expr.lit (.natVal 0))))
          if (← isPosNatExpr zArgs[1]!) then
            return (← extractCsPG85 roles fuel (← mkEq zArgs[0]! (Expr.lit (.natVal 0))))
        else if zFn.isConstOf ``HOr.hOr && zArgs.size >= 6 then
          let c1 ← extractCsPG85 roles fuel (← mkEq zArgs[4]! (Expr.lit (.natVal 0)))
          let c2 ← extractCsPG85 roles fuel (← mkEq zArgs[5]! (Expr.lit (.natVal 0)))
          return c1 ++ c2
        else if zFn.isConstOf ``Nat.gcd && zArgs.size == 2 then
          let c1 ← extractCsPG85 roles fuel (← mkEq zArgs[0]! (Expr.lit (.natVal 0)))
          let c2 ← extractCsPG85 roles fuel (← mkEq zArgs[1]! (Expr.lit (.natVal 0)))
          return c1 ++ c2
      else
        -- Closes e08: symmetric additive cancellation (m + n = m AND m = m + n)
        let lFn := lhs.getAppFn
        let lArgs := lhs.getAppArgs
        if lFn.isConstOf ``HAdd.hAdd && lArgs.size >= 6 then
          if lArgs[4]! == rhs then
            return (← extractCsPG85 roles fuel (← mkEq lArgs[5]! (Expr.lit (.natVal 0))))
          if lArgs[5]! == rhs then
            return (← extractCsPG85 roles fuel (← mkEq lArgs[4]! (Expr.lit (.natVal 0))))
        let rFn := rhs.getAppFn
        let rArgs := rhs.getAppArgs
        if rFn.isConstOf ``HAdd.hAdd && rArgs.size >= 6 then
          if rArgs[4]! == lhs then
            return (← extractCsPG85 roles fuel (← mkEq rArgs[5]! (Expr.lit (.natVal 0))))
          if rArgs[5]! == lhs then
            return (← extractCsPG85 roles fuel (← mkEq rArgs[4]! (Expr.lit (.natVal 0))))
    let domW ← whnfAll raw
    match domW with
    -- Closes e06: both (α → False) and (α → Empty) plus double-negation ((P → False) → False)
    | .forallE _ d cod _ =>
      let codW ← whnfAll cod
      if codW.isConstOf ``False || codW.isConstOf ``Empty then
        let dW ← whnfAll d
        match dW with
        | .fvar fid =>
          if isOuterRole roles fid then
            let dTy ← inferType dW
            if (← isNonPropTypeSort dTy) then
              return [.fvarEq fid (Expr.const ``Empty [])]
          return []
        | .forallE _ innerD innerCod _ =>
          let innerCodW ← whnfAll innerCod
          if innerCodW.isConstOf ``False || innerCodW.isConstOf ``Empty then
            return (← extractCsPG85 roles fuel innerD)
          let innerDW ← whnfAll innerD
          if innerDW.isConstOf ``True || innerDW.isConstOf ``Unit || innerDW.isConstOf ``PUnit then
            return (← extractCsPG85 roles fuel (mkForall `_ .default innerCod (Expr.const ``False [])))
          return []
        | _ =>
          let dFn := dW.getAppFn
          let dArgs := dW.getAppArgs
          if (dFn.isConstOf ``PLift || dFn.isConstOf ``ULift) && dArgs.size == 1 then
            return (← extractCsPG85 roles fuel (mkForall `_ .default dArgs[0]! (Expr.const ``False [])))
          if dFn.isConstOf ``Or && dArgs.size == 2 then
            let c1 ← extractCsPG85 roles fuel (mkForall `_ .default dArgs[0]! (Expr.const ``False []))
            let c2 ← extractCsPG85 roles fuel (mkForall `_ .default dArgs[1]! (Expr.const ``False []))
            return c1 ++ c2
          if (dFn.isConstOf ``And || dFn.isConstOf ``PProd || dFn.isConstOf ``Prod) && dArgs.size == 2 then
            let lW ← whnfAll dArgs[0]!
            let rW ← whnfAll dArgs[1]!
            if lW.isConstOf ``True || lW.isConstOf ``Unit || lW.isConstOf ``PUnit then
              return (← extractCsPG85 roles fuel (mkForall `_ .default dArgs[1]! (Expr.const ``False [])))
            if rW.isConstOf ``True || rW.isConstOf ``Unit || rW.isConstOf ``PUnit then
              return (← extractCsPG85 roles fuel (mkForall `_ .default dArgs[0]! (Expr.const ``False [])))
          return []
      else
        let dW ← whnfAll d
        if dW.isConstOf ``True || dW.isConstOf ``Unit || dW.isConstOf ``PUnit then
          return (← extractCsPG85 roles fuel cod)
        return []
    | _ =>
      let fn := domW.getAppFn
      let args := domW.getAppArgs
      match fn with
      | .const nm _ =>
        if nm == ``Eq && args.size == 3 then
          let lW ← whnfAll args[1]!
          let rW ← whnfAll args[2]!
          match lW, rW with
          | .fvar fid1, .fvar fid2 =>
            if fid1 == fid2 then return []
            else
              let mut out : List ConstraintBinding := []
              if isOuterRole roles fid1 then out := out ++ [.fvarEq fid1 rW]
              if isOuterRole roles fid2 then out := out ++ [.fvarEq fid2 lW]
              return out
          | .fvar fid, other =>
            if isOuterRole roles fid && !other.containsFVar fid then return [.fvarEq fid other]
            else return []
          | other, .fvar fid =>
            if isOuterRole roles fid && !other.containsFVar fid then return [.fvarEq fid other]
            else return []
          | _, _ => return []
        else return []
      | _ => return []

def instantiateForallPrefix : Expr → List Expr → Expr
  | ty, [] => ty
  | .forallE _ _ body _, a :: rest => instantiateForallPrefix (body.instantiate1 a) rest
  | ty, _ :: _ => ty

def extractNegatedClassHead (env : Environment) (dom : Expr) : MetaM (Option (Name × Expr)) := do
  let domW ← whnfAll dom
  match domW with
  | .forallE _ d cod _ =>
    let codW ← whnfAll cod
    if codW.isConstOf ``False || codW.isConstOf ``Empty then
      match (← getClassHeadName env d) with
      | some clsNm => return some (clsNm, d)
      | none => return none
    else return none
  | _ => return none

def extractNegatedClassHeads (env : Environment) (fuel : Nat) (dom : Expr) : MetaM (List (Name × Expr)) := do
  match fuel with
  | 0 => return []
  | fuel + 1 =>
    let domW ← whnfAll dom
    let fn := domW.getAppFn
    let args := domW.getAppArgs
    if (fn.isConstOf ``PLift || fn.isConstOf ``ULift || fn.isConstOf ``Nonempty) && args.size == 1 then
      return (← extractNegatedClassHeads env fuel args[0]!)
    if (fn.isConstOf ``Exists || fn.isConstOf ``Subtype ||
        fn.isConstOf ``PSigma || fn.isConstOf ``Sigma) && args.size == 2 then
      return (← withLocalDecl `_ .default args[0]! fun fvar => do
        let applied := (mkApp args[1]!.consumeMData fvar).headBeta
        let innerNegs ← extractNegatedClassHeads env fuel applied
        return innerNegs.filter fun (_, d) => !d.containsFVar fvar.fvarId!)
    if (fn.isConstOf ``And || fn.isConstOf ``PProd || fn.isConstOf ``Prod) && args.size == 2 then
      let l ← extractNegatedClassHeads env fuel args[0]!
      let r ← extractNegatedClassHeads env fuel args[1]!
      return l ++ r
    if fn.isConstOf ``Or && args.size == 2 then
      let lW ← whnfAll args[0]!
      let rW ← whnfAll args[1]!
      if lW.isConstOf ``False then return (← extractNegatedClassHeads env fuel args[1]!)
      if rW.isConstOf ``False then return (← extractNegatedClassHeads env fuel args[0]!)
      return []
    if fn.isConstOf ``Iff && args.size == 2 then
      let lW ← whnfAll args[0]!
      let rW ← whnfAll args[1]!
      if lW.isConstOf ``True then return (← extractNegatedClassHeads env fuel args[1]!)
      if rW.isConstOf ``True then return (← extractNegatedClassHeads env fuel args[0]!)
      if rW.isConstOf ``False then
        return (← extractNegatedClassHeads env fuel (mkForall `_ .default args[0]! (Expr.const ``False [])))
      if lW.isConstOf ``False then
        return (← extractNegatedClassHeads env fuel (mkForall `_ .default args[1]! (Expr.const ``False [])))
      return []
    match domW with
    | .forallE _ d cod _ =>
      let codW ← whnfAll cod
      if codW.isConstOf ``False || codW.isConstOf ``Empty then
        let dW ← whnfAll d
        match dW with
        | .forallE _ innerD innerCod _ =>
          let innerCodW ← whnfAll innerCod
          if innerCodW.isConstOf ``False || innerCodW.isConstOf ``Empty then
            return (← extractNegatedClassHeads env fuel innerD)
          let innerDW ← whnfAll innerD
          if innerDW.isConstOf ``True || innerDW.isConstOf ``Unit || innerDW.isConstOf ``PUnit then
            return (← extractNegatedClassHeads env fuel (mkForall `_ .default innerCod (Expr.const ``False [])))
          match (← getClassHeadName env d) with
          | some clsNm => return [(clsNm, d)]
          | none => return []
        | _ =>
          let dFn := dW.getAppFn
          let dArgs := dW.getAppArgs
          if (dFn.isConstOf ``PLift || dFn.isConstOf ``ULift || dFn.isConstOf ``Nonempty) && dArgs.size == 1 then
            let unwrapped ← extractNegatedClassHeads env fuel (mkForall `_ .default dArgs[0]! (Expr.const ``False []))
            if !unwrapped.isEmpty then
              return unwrapped
          match (← getClassHeadName env d) with
          | some clsNm => return [(clsNm, d)]
          | none =>
            if (dFn.isConstOf ``Or || dFn.isConstOf ``Sum || dFn.isConstOf ``PSum) && dArgs.size == 2 then
              let c1 ← extractNegatedClassHeads env fuel (mkForall `_ .default dArgs[0]! (Expr.const ``False []))
              let c2 ← extractNegatedClassHeads env fuel (mkForall `_ .default dArgs[1]! (Expr.const ``False []))
              return c1 ++ c2
            if (dFn.isConstOf ``And || dFn.isConstOf ``PProd || dFn.isConstOf ``Prod) && dArgs.size == 2 then
              let lW ← whnfAll dArgs[0]!
              let rW ← whnfAll dArgs[1]!
              if lW.isConstOf ``True || lW.isConstOf ``Unit || lW.isConstOf ``PUnit then
                return (← extractNegatedClassHeads env fuel (mkForall `_ .default dArgs[1]! (Expr.const ``False [])))
              if rW.isConstOf ``True || rW.isConstOf ``Unit || rW.isConstOf ``PUnit then
                return (← extractNegatedClassHeads env fuel (mkForall `_ .default dArgs[0]! (Expr.const ``False [])))
            return []
      else
        let dW ← whnfAll d
        if dW.isConstOf ``True || dW.isConstOf ``Unit || dW.isConstOf ``PUnit then
          return (← extractNegatedClassHeads env fuel cod)
        return []
    | _ => return []

def checkNegatedClassConflict (env : Environment) (targets : List Expr) (cand : Expr)
    : MetaM (List AuditFinding) := do
  for t in targets do
    if (← isDefEq t cand) then
      match (← getClassHeadName env cand) with
      | some clsNm => return [.rejectEqPinnedClass clsNm]
      | none => pure ()
  return []

mutual

partial def walkCtorWith (extractFn : List (FVarId × BinderRole) → Nat → Expr → MetaM (List ConstraintBinding))
    (isolateDom : Bool) (env : Environment) (roles : List (FVarId × BinderRole))
    (cs : List ConstraintBinding) (ctorClassBinders : List Expr)
    (specFuel : Nat) (ty : Expr) (headerVisited : NameSet) (acc : List AuditFinding)
    (negClasses : List Expr := []) (inDom : Bool := false)
    : MetaM (NameSet × List AuditFinding) := do
  match ty.consumeMData with
  | .forallE n dom body bi =>
    let domCs := if isolateDom then [] else cs
    let domCB := if isolateDom then [] else ctorClassBinders
    let domNeg := if isolateDom then [] else negClasses
    let domIn := if isolateDom then true else inDom
    let (v1, a1) ← walkExprWith extractFn isolateDom env roles domCs domCB specFuel dom headerVisited acc domNeg domIn
    let newCs ← extractFn roles 16 dom
    let cs' := newCs ++ cs
    let found ← if inDom then pure [] else checkClassBindersWith applyConstraintsFixpoint env roles cs' ctorClassBinders
    let isCls := (← getClassHeadName env dom).isSome
    let cb' := if isCls then dom :: ctorClassBinders else ctorClassBinders
    let negList ← if isolateDom && !inDom then extractNegatedClassHeads env 8 dom else pure []
    let neg' := (negList.map Prod.snd) ++ negClasses
    let foundNeg ← if isolateDom && !inDom then do
      let mut out : List AuditFinding := []
      for (_, dCls) in negList do
        out := out ++ (← checkNegatedClassConflict env ctorClassBinders dCls)
      if isCls then
        out := out ++ (← checkNegatedClassConflict env negClasses dom)
      pure out
    else pure []
    withLocalDecl n bi dom fun fvar =>
      walkCtorWith extractFn isolateDom env ((fvar.fvarId!, .forallParam) :: roles) cs' cb' specFuel (body.instantiate1 fvar) v1 (a1 ++ found ++ foundNeg) neg' inDom
  | .letE n tyDecl val body _ =>
    let letCs := if isolateDom then [] else cs
    let letCB := if isolateDom then [] else ctorClassBinders
    let letNeg := if isolateDom then [] else negClasses
    let letIn := if isolateDom then true else inDom
    let (v1, a1) ← walkExprWith extractFn isolateDom env roles letCs letCB specFuel tyDecl headerVisited acc letNeg letIn
    let (v2, a2) ← walkExprWith extractFn isolateDom env roles letCs letCB specFuel val v1 a1 letNeg letIn
    withLetDecl n tyDecl val fun fvar => do
      let roles' := (fvar.fvarId!, .letLocal) :: roles
      let valW ← whnfAll val
      let mut cs' := (.fvarEq fvar.fvarId! valW) :: cs
      match valW with
      | .fvar outerFid =>
        if isOuterRole roles outerFid then
          cs' := (.fvarEq outerFid fvar) :: cs'
      | _ => pure ()
      walkCtorWith extractFn isolateDom env roles' cs' ctorClassBinders specFuel (body.instantiate1 fvar) v2 a2 negClasses inDom
  | _ => return (headerVisited, acc)

partial def expandDeclWith (extractFn : List (FVarId × BinderRole) → Nat → Expr → MetaM (List ConstraintBinding))
    (isolateDom : Bool) (env : Environment) (roles : List (FVarId × BinderRole))
    (cs : List ConstraintBinding) (classBinders : List Expr)
    (specFuel : Nat) (nm : Name) (headerVisited : NameSet) (acc : List AuditFinding)
    (negClasses : List Expr := []) (inDom : Bool := false)
    : MetaM (NameSet × List AuditFinding) := do
  if !isLocalDecl env nm || isClassProjectionFn env nm then
    return (headerVisited, acc)
  if specFuel == 0 then
    return (headerVisited, acc ++ [.rejectSpecFuelExhausted nm])
  let mut vCur := headerVisited
  let mut aCur := acc
  match env.find? nm with
  | some (.defnInfo d) =>
    if !vCur.contains nm then
      vCur := vCur.insert nm
      let (vt, aty) ← walkExprWith extractFn isolateDom env [] [] [] (specFuel - 1) d.type vCur aCur [] false
      vCur := vt; aCur := aty
    walkExprWith extractFn isolateDom env roles cs classBinders (specFuel - 1) d.value vCur aCur negClasses inDom
  | some (.inductInfo indVal) =>
    for ctorNm in indVal.ctors do
      match env.find? ctorNm with
      | some ci =>
        let (vN, aN) ← walkCtorWith extractFn isolateDom env roles cs classBinders (specFuel - 1) ci.type vCur aCur negClasses inDom
        vCur := vN; aCur := aN
      | none => pure ()
    return (vCur, aCur)
  | _ => return (vCur, aCur)

partial def walkExprWith (extractFn : List (FVarId × BinderRole) → Nat → Expr → MetaM (List ConstraintBinding))
    (isolateDom : Bool) (env : Environment) (roles : List (FVarId × BinderRole))
    (cs : List ConstraintBinding) (classBinders : List Expr)
    (specFuel : Nat) (e : Expr) (headerVisited : NameSet) (acc : List AuditFinding)
    (negClasses : List Expr := []) (inDom : Bool := false)
    : MetaM (NameSet × List AuditFinding) := do
  let eClean := e.consumeMData
  match eClean with
  | .forallE n dom body bi =>
    let domCs := if isolateDom then [] else cs
    let domCB := if isolateDom then [] else classBinders
    let domNeg := if isolateDom then [] else negClasses
    let domIn := if isolateDom then true else inDom
    let (v1, a1) ← walkExprWith extractFn isolateDom env roles domCs domCB specFuel dom headerVisited acc domNeg domIn
    let newCs ← extractFn roles 16 dom
    let cs' := newCs ++ cs
    let found ← if inDom then pure [] else checkClassBindersWith applyConstraintsFixpoint env roles cs' classBinders
    let isCls := (← getClassHeadName env dom).isSome
    let cb' := if isCls then dom :: classBinders else classBinders
    let negList ← if isolateDom && !inDom then extractNegatedClassHeads env 8 dom else pure []
    let neg' := (negList.map Prod.snd) ++ negClasses
    let foundNeg ← if isolateDom && !inDom then do
      let mut out : List AuditFinding := []
      for (_, dCls) in negList do
        out := out ++ (← checkNegatedClassConflict env classBinders dCls)
      if isCls then
        out := out ++ (← checkNegatedClassConflict env negClasses dom)
      pure out
    else pure []
    withLocalDecl n bi dom fun fvar => do
      let roles' := (fvar.fvarId!, .forallParam) :: roles
      let foundSelf ← if !inDom && isCls then checkClassBindersWith applyConstraintsFixpoint env roles' cs' [dom] else pure []
      walkExprWith extractFn isolateDom env roles' cs' cb' specFuel (body.instantiate1 fvar) v1 (a1 ++ found ++ foundSelf ++ foundNeg) neg' inDom
  | .letE n tyDecl val body _ =>
    let letCs := if isolateDom then [] else cs
    let letCB := if isolateDom then [] else classBinders
    let letNeg := if isolateDom then [] else negClasses
    let letIn := if isolateDom then true else inDom
    let (v1, a1) ← walkExprWith extractFn isolateDom env roles letCs letCB specFuel tyDecl headerVisited acc letNeg letIn
    let (v2, a2) ← walkExprWith extractFn isolateDom env roles letCs letCB specFuel val v1 a1 letNeg letIn
    withLetDecl n tyDecl val fun fvar => do
      let roles' := (fvar.fvarId!, .letLocal) :: roles
      let valW ← whnfAll val
      let mut cs' := (.fvarEq fvar.fvarId! valW) :: cs
      match valW with
      | .fvar outerFid =>
        if isOuterRole roles outerFid then
          cs' := (.fvarEq outerFid fvar) :: cs'
      | _ => pure ()
      walkExprWith extractFn isolateDom env roles' cs' classBinders specFuel (body.instantiate1 fvar) v2 a2 negClasses inDom
  | .lam n dom body bi =>
    let domCs := if isolateDom then [] else cs
    let domCB := if isolateDom then [] else classBinders
    let domNeg := if isolateDom then [] else negClasses
    let domIn := if isolateDom then true else inDom
    let (v1, a1) ← walkExprWith extractFn isolateDom env roles domCs domCB specFuel dom headerVisited acc domNeg domIn
    withLocalDecl n bi dom fun fvar =>
      walkExprWith extractFn isolateDom env ((fvar.fvarId!, .innerLam) :: roles) cs classBinders specFuel (body.instantiate1 fvar) v1 a1 negClasses inDom
  | .const nm _ =>
    expandDeclWith extractFn isolateDom env roles cs classBinders specFuel nm headerVisited acc negClasses inDom
  | .app _ _ =>
    let fn := eClean.getAppFn
    let args := eClean.getAppArgs
    let mut vCur := headerVisited
    let mut aCur := acc
    let fnIsLocal := match fn with | .const nm _ => isLocalDecl env nm && !isClassProjectionFn env nm | _ => false
    let eHeadW ← whnfAll eClean
    if eHeadW != eClean then
      if fnIsLocal then
        if specFuel == 0 then
          let hnm := match fn with | .const n _ => n | _ => `whnf_local
          return (vCur, aCur ++ [.rejectSpecFuelExhausted hnm])
        else
          let (vw, aw) ← walkExprWith extractFn isolateDom env roles cs classBinders (specFuel - 1) eHeadW vCur aCur negClasses inDom
          vCur := vw; aCur := aw
      else
        let isGoalNeg := isolateDom && (fn.isConstOf ``Not || fn.isConstOf ``Ne)
        let wCs := if isGoalNeg then [] else cs
        let wCB := if isGoalNeg then [] else classBinders
        let wNeg := if isGoalNeg then [] else negClasses
        let wIn := if isGoalNeg then true else inDom
        let (vw, aw) ← walkExprWith extractFn isolateDom env roles wCs wCB specFuel eHeadW vCur aCur wNeg wIn
        vCur := vw; aCur := aw
    else
      match fn with
      | .const nm lvls =>
        if fnIsLocal then
          match env.find? nm with
          | some (.inductInfo indVal) =>
            let numTake := min indVal.numParams args.size
            if numTake > 0 then
              if specFuel == 0 then
                return (vCur, aCur ++ [.rejectSpecFuelExhausted nm])
              else
                let paramVals := args.toList.take numTake
                for ctorNm in indVal.ctors do
                  match env.find? ctorNm with
                  | some ci =>
                    let ctorTy := ci.type.instantiateLevelParams ci.levelParams lvls
                    let specTy := instantiateForallPrefix ctorTy paramVals
                    let (vc, ac) ← walkCtorWith extractFn isolateDom env roles cs classBinders (specFuel - 1) specTy vCur aCur negClasses inDom
                    vCur := vc; aCur := ac
                  | none => pure ()
            else
              let (ve, ae) ← expandDeclWith extractFn isolateDom env roles cs classBinders specFuel nm vCur aCur negClasses inDom
              vCur := ve; aCur := ae
          | _ =>
            let (ve, ae) ← expandDeclWith extractFn isolateDom env roles cs classBinders specFuel nm vCur aCur negClasses inDom
            vCur := ve; aCur := ae
        else pure ()
      | _ => pure ()
    let isPosConn :=
      fn.isConstOf ``And || fn.isConstOf ``Or ||
      fn.isConstOf ``Prod || fn.isConstOf ``PProd ||
      fn.isConstOf ``Sum || fn.isConstOf ``PSum ||
      fn.isConstOf ``PLift || fn.isConstOf ``ULift ||
      fn.isConstOf ``Nonempty
    let keepCtx := (!isolateDom) || (isPosConn && !inDom)
    let argCs := if keepCtx then cs else []
    let argCB := if !isolateDom then classBinders else []
    let argNeg := if keepCtx then negClasses else []
    let argIn := if keepCtx then inDom else true
    for arg in args do
      let (vn, an) ← walkExprWith extractFn isolateDom env roles argCs argCB specFuel arg vCur aCur argNeg argIn
      vCur := vn; aCur := an
    return (vCur, aCur)
  | _ => return (headerVisited, acc)

end

def classifyAxiomInv10b (axNm : Name) : Option AuditFinding :=
  if allowedAxioms.contains axNm then none
  else if axNm == ``sorryAx then some (.rejectSorryAxiom axNm)
  else if axNm == `Lean.ofReduceBool || axNm == `Lean.ofReduceNat || axNm == `Lean.trustCompiler then
    some (.rejectCompilerTrust axNm)
  else some (.rejectCustomAxiom axNm)

def auditInv10bAxioms (nm : Name) : MetaM (List AuditFinding) := do
  let env ← getEnv
  match env.find? nm with
  | none => return [.rejectMissingDecl nm]
  | some _ =>
    let axs ← Lean.collectAxioms nm
    let mut out : List AuditFinding := []
    for ax in axs.toList do
      match classifyAxiomInv10b ax with
      | some f => out := out ++ [f]
      | none => pure ()
    return out

def auditDeclPG84 (specFuel : Nat) (nm : Name) : MetaM (List AuditFinding) := do
  let env ← getEnv
  match env.find? nm with
  | none => return [.rejectMissingDecl nm]
  | some ci =>
    let axFindings ← auditInv10bAxioms nm
    let (_, metaFindings) ← walkExprWith extractCsPG84 false env [] [] [] specFuel ci.type (NameSet.empty.insert nm) []
    return axFindings ++ metaFindings

def auditDeclPG85 (specFuel : Nat) (nm : Name) : MetaM (List AuditFinding) := do
  let env ← getEnv
  match env.find? nm with
  | none => return [.rejectMissingDecl nm]
  | some ci =>
    let axFindings ← auditInv10bAxioms nm
    let (_, metaFindings) ← walkExprWith extractCsPG85 true env [] [] [] specFuel ci.type (NameSet.empty.insert nm) []
    return axFindings ++ metaFindings

end PG85UnifiedAudit

namespace PG85CounterModelCorpus

theorem e01_true_eq_beq_zero (n : Nat) (h : true = (n == 0)) [hn : NeZero n] : 2 + 2 = 5 := by
  cases n with
  | zero => exact absurd rfl hn.out
  | succ _ => cases h

theorem e02_nat_beq_eq_true (n : Nat) (h : Nat.beq n 0 = true) [hn : NeZero n] : 2 + 2 = 5 := by
  cases n with
  | zero => exact absurd rfl hn.out
  | succ _ => cases h

theorem e03_and_wrapped_eq_zero (n : Nat) [hn : NeZero n] (h : True ∧ n = 0) : 2 + 2 = 5 :=
  absurd h.2 hn.out

theorem e04_iff_true_eq_zero (n : Nat) [hn : NeZero n] (h : (n = 0) ↔ True) : 2 + 2 = 5 :=
  absurd (h.2 trivial) hn.out

theorem e05_double_neg_eq_zero (n : Nat) [hn : NeZero n] (h : ¬ (n ≠ 0)) : 2 + 2 = 5 :=
  False.elim (h hn.out)

theorem e05b_double_neg_before_class (n : Nat) (h : ¬ (n ≠ 0)) [hn : NeZero n] : 2 + 2 = 5 :=
  False.elim (h hn.out)

theorem e06_carrier_arrow_empty (α : Type) (h : α → Empty) [hi : Inhabited α] : 2 + 2 = 5 :=
  Empty.elim (h hi.default)

theorem e07_pos_const_mul_eq_zero (n : Nat) (h : 2 * n = 0) [hn : NeZero n] : 2 + 2 = 5 := by
  have h0 : n = 0 := by omega
  exact absurd h0 hn.out

theorem e08_flipped_add_cancel (m n : Nat) (h : m = m + n) [hn : NeZero n] : 2 + 2 = 5 := by
  have h0 : n = 0 := by omega
  exact absurd h0 hn.out

theorem e09_min_self_eq_zero (n : Nat) (h : min n n = 0) [hn : NeZero n] : 2 + 2 = 5 := by
  have h0 : n = 0 := by omega
  exact absurd h0 hn.out

theorem e10_add_le_cancel (n : Nat) (h : n + 1 ≤ 1) [hn : NeZero n] : 2 + 2 = 5 := by
  have h0 : n = 0 := by omega
  exact absurd h0 hn.out

-- 6 Clean targets (must yield 0 false positives in PG85)
theorem clean01_and_clean (n : Nat) (h : True ∧ n = 0) : n = 0 := h.2
theorem clean02_iff_clean (n : Nat) (h : (n = 0) ↔ True) : n = 0 := h.2 trivial
theorem clean03_double_neg_clean (n : Nat) (h : ¬ (n ≠ 0)) : n = 0 := by omega
theorem clean04_pos_mul_clean (n : Nat) (h : 2 * n = 0) : n = 0 := by omega
theorem clean05_nezero_fin_zero (n : Nat) [NeZero n] : (0 : Fin n).val = 0 := rfl
theorem clean06_decidable_eq_refl {α : Type} [DecidableEq α] (x : α) :
    (if x = x then (1 : Nat) else 0) = 1 := by simp

theorem clean07_single_neg_hyp (n : Nat) [NeZero n] (h : n ≠ 0) : (0 : Fin n).val = 0 :=
  let _ := h; rfl

theorem clean08_imp_from_zero (n : Nat) [NeZero n] (h : n = 0 → True) : (0 : Fin n).val = 0 :=
  let _ := h; rfl

end PG85CounterModelCorpus

namespace PG85FormalSoundness

inductive GateVerdict where
  | clean
  | rejectMeta
  | rejectInv10b
  | rejectExternTrust
  | rejectFreshReplay
  deriving DecidableEq, Repr

def combineGate (v1 v2 : GateVerdict) : GateVerdict :=
  match v1 with
  | .clean => v2
  | _ => v1

def quadVerdict (vMeta vInv10b vExtern vFresh : GateVerdict) : GateVerdict :=
  combineGate vMeta (combineGate vInv10b (combineGate vExtern vFresh))

theorem t01_true_eq_beq_zero_iff (n : Nat) : (true = (n == 0)) ↔ n = 0 := by
  cases n <;> simp

theorem t02_nat_beq_zero_true_iff (n : Nat) : Nat.beq n 0 = true ↔ n = 0 := by
  cases n <;> simp [Nat.beq]

theorem t03_and_projection_right_sound (P : Prop) (n : Nat) (h : P ∧ n = 0) : n = 0 :=
  h.2

theorem t04_iff_true_iff_self (n : Nat) : ((n = 0) ↔ True) ↔ n = 0 := by
  simp

theorem t05_double_neg_eq_zero_iff (n : Nat) : (¬ (n ≠ 0)) ↔ n = 0 := by
  omega

theorem t06_arrow_empty_inhabited_contradiction (α : Type) (h : α → Empty) (hi : Inhabited α) : False :=
  Empty.elim (h hi.default)

theorem t07_pos_const_mul_eq_zero_iff (k n : Nat) (hk : 0 < k) : k * n = 0 ↔ n = 0 := by
  constructor
  · intro h
    cases Nat.mul_eq_zero.mp h with
    | inl hk0 => omega
    | inr hn0 => exact hn0
  · intro h; subst h; simp

theorem t08_flipped_add_cancel_iff (m n : Nat) : m = m + n ↔ n = 0 := by
  omega

theorem t09_min_self_eq_zero_iff (n : Nat) : min n n = 0 ↔ n = 0 := by
  omega

theorem t10_add_le_cancel_iff (n k : Nat) : n + k ≤ k ↔ n = 0 := by
  omega

theorem t11_inv10b_rejects_sorry_and_all_three_compiler_trust_axioms :
    PG85UnifiedAudit.classifyAxiomInv10b ``sorryAx = some (.rejectSorryAxiom ``sorryAx) ∧
    PG85UnifiedAudit.classifyAxiomInv10b `Lean.ofReduceBool = some (.rejectCompilerTrust `Lean.ofReduceBool) ∧
    PG85UnifiedAudit.classifyAxiomInv10b `Lean.ofReduceNat = some (.rejectCompilerTrust `Lean.ofReduceNat) ∧
    PG85UnifiedAudit.classifyAxiomInv10b `Lean.trustCompiler = some (.rejectCompilerTrust `Lean.trustCompiler) ∧
    PG85UnifiedAudit.classifyAxiomInv10b `propext = none ∧
    PG85UnifiedAudit.classifyAxiomInv10b `Classical.choice = none ∧
    PG85UnifiedAudit.classifyAxiomInv10b `Quot.sound = none := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem t12_quad_verdict_clean_iff_all_four_clean (v1 v2 v3 v4 : GateVerdict) :
    quadVerdict v1 v2 v3 v4 = .clean ↔ (v1 = .clean ∧ v2 = .clean ∧ v3 = .clean ∧ v4 = .clean) := by
  cases v1 <;> simp [quadVerdict, combineGate]
  cases v2 <;> simp
  cases v3 <;> simp

theorem t13_quad_verdict_extern_taint_dominates (v1 v2 v4 : GateVerdict) :
    quadVerdict v1 v2 .rejectExternTrust v4 ≠ .clean := by
  intro h
  have ⟨_, _, h3, _⟩ := (t12_quad_verdict_clean_iff_all_four_clean v1 v2 .rejectExternTrust v4).1 h
  cases h3

def evalGateV85Core (s1 s2 s3 s4 s5 : Nat) : Nat :=
  4200
  + 70 * (s1 - 60) + 65 * (s2 - 60) + 60 * (s3 - 60) + 55 * (s4 - 60) + 50 * (s5 - 60)
  + 2 * (s1 - 60) * (s2 - 60)
  + 2 * (s2 - 60) * (s3 - 60)
  + 2 * (s3 - 60) * (s4 - 60)
  + 2 * (s4 - 60) * (s5 - 60)

def gateV85Bps (s1 s2 s3 s4 s5 : Nat) (externClean axiomsOk freshOk : Bool) : Int :=
  if s1 > 100 ∨ s2 > 100 ∨ s3 > 100 ∨ s4 > 100 ∨ s5 > 100 then -29000
  else if s1 < 60 ∨ s2 < 60 ∨ s3 < 60 ∨ s4 < 60 ∨ s5 < 60 then -26000
  else if !axiomsOk then -29800
  else if !externClean then -29700
  else if !freshOk then -29500
  else (evalGateV85Core s1 s2 s3 s4 s5 : Int)

theorem t14_gate_v85_min_max_bounds (s1 s2 s3 s4 s5 : Nat)
    (h1 : 60 ≤ s1 ∧ s1 ≤ 100) (h2 : 60 ≤ s2 ∧ s2 ≤ 100) (h3 : 60 ≤ s3 ∧ s3 ≤ 100)
    (h4 : 60 ≤ s4 ∧ s4 ≤ 100) (h5 : 60 ≤ s5 ∧ s5 ≤ 100) :
    4200 ≤ evalGateV85Core s1 s2 s3 s4 s5 ∧ evalGateV85Core s1 s2 s3 s4 s5 ≤ 29000 := by
  dsimp only [evalGateV85Core]
  have p12 : 2 * (s1 - 60) * (s2 - 60) ≤ 80 * 40 := Nat.mul_le_mul (show 2 * (s1 - 60) ≤ 80 by omega) (show s2 - 60 ≤ 40 by omega)
  have p23 : 2 * (s2 - 60) * (s3 - 60) ≤ 80 * 40 := Nat.mul_le_mul (show 2 * (s2 - 60) ≤ 80 by omega) (show s3 - 60 ≤ 40 by omega)
  have p34 : 2 * (s3 - 60) * (s4 - 60) ≤ 80 * 40 := Nat.mul_le_mul (show 2 * (s3 - 60) ≤ 80 by omega) (show s4 - 60 ≤ 40 by omega)
  have p45 : 2 * (s4 - 60) * (s5 - 60) ≤ 80 * 40 := Nat.mul_le_mul (show 2 * (s4 - 60) ≤ 80 by omega) (show s5 - 60 ≤ 40 by omega)
  omega

theorem t15_gate_v85_extern_or_axiom_separation_gap (s1 s2 s3 s4 s5 : Nat)
    (h1 : 60 ≤ s1 ∧ s1 ≤ 100) (h2 : 60 ≤ s2 ∧ s2 ≤ 100) (h3 : 60 ≤ s3 ∧ s3 ≤ 100)
    (h4 : 60 ≤ s4 ∧ s4 ≤ 100) (h5 : 60 ≤ s5 ∧ s5 ≤ 100) :
    gateV85Bps s1 s2 s3 s4 s5 true true true - gateV85Bps s1 s2 s3 s4 s5 false true true ≥ 33900 ∧
    gateV85Bps s1 s2 s3 s4 s5 true true true - gateV85Bps s1 s2 s3 s4 s5 true false true ≥ 34000 ∧
    gateV85Bps s1 s2 s3 s4 s5 true true true - gateV85Bps s1 s2 s3 s4 s5 true true false ≥ 33700 := by
  have ⟨hlow, _⟩ := t14_gate_v85_min_max_bounds s1 s2 s3 s4 s5 h1 h2 h3 h4 h5
  have ho : ¬ (s1 > 100 ∨ s2 > 100 ∨ s3 > 100 ∨ s4 > 100 ∨ s5 > 100) := by omega
  have hf : ¬ (s1 < 60 ∨ s2 < 60 ∨ s3 < 60 ∨ s4 < 60 ∨ s5 < 60) := by omega
  dsimp only [gateV85Bps]
  simp [ho, hf]
  omega

theorem t16_gate_v85_strict_step_monotonicity (s1 s2 s3 s4 s5 : Nat) (h1 : 60 ≤ s1) :
    evalGateV85Core (s1 + 1) s2 s3 s4 s5 ≥ evalGateV85Core s1 s2 s3 s4 s5 + 70 := by
  dsimp only [evalGateV85Core]
  have hs1 : s1 + 1 - 60 = (s1 - 60) + 1 := by omega
  rw [hs1]
  have hm : 2 * ((s1 - 60) + 1) * (s2 - 60) = 2 * (s1 - 60) * (s2 - 60) + 2 * (s2 - 60) := by
    have h_a : 2 * ((s1 - 60) + 1) = 2 * (s1 - 60) + 2 := by omega
    rw [h_a, Nat.add_mul]
  omega

theorem t17_nezero_and_ne_zero_jointly_satisfiable :
    ∃ n : Nat, NeZero n ∧ n ≠ 0 :=
  ⟨1, ⟨Nat.succ_ne_zero 0⟩, Nat.succ_ne_zero 0⟩

end PG85FormalSoundness

#print axioms PG85FormalSoundness.t01_true_eq_beq_zero_iff
#print axioms PG85FormalSoundness.t02_nat_beq_zero_true_iff
#print axioms PG85FormalSoundness.t03_and_projection_right_sound
#print axioms PG85FormalSoundness.t04_iff_true_iff_self
#print axioms PG85FormalSoundness.t05_double_neg_eq_zero_iff
#print axioms PG85FormalSoundness.t06_arrow_empty_inhabited_contradiction
#print axioms PG85FormalSoundness.t07_pos_const_mul_eq_zero_iff
#print axioms PG85FormalSoundness.t08_flipped_add_cancel_iff
#print axioms PG85FormalSoundness.t09_min_self_eq_zero_iff
#print axioms PG85FormalSoundness.t10_add_le_cancel_iff
#print axioms PG85FormalSoundness.t11_inv10b_rejects_sorry_and_all_three_compiler_trust_axioms
#print axioms PG85FormalSoundness.t12_quad_verdict_clean_iff_all_four_clean
#print axioms PG85FormalSoundness.t13_quad_verdict_extern_taint_dominates
#print axioms PG85FormalSoundness.t14_gate_v85_min_max_bounds
#print axioms PG85FormalSoundness.t15_gate_v85_extern_or_axiom_separation_gap
#print axioms PG85FormalSoundness.t16_gate_v85_strict_step_monotonicity
#print axioms PG85FormalSoundness.t17_nezero_and_ne_zero_jointly_satisfiable

#eval show CommandElabM Unit from do
  let badTargets : List Name := [
    `PG85CounterModelCorpus.e01_true_eq_beq_zero,
    `PG85CounterModelCorpus.e02_nat_beq_eq_true,
    `PG85CounterModelCorpus.e03_and_wrapped_eq_zero,
    `PG85CounterModelCorpus.e04_iff_true_eq_zero,
    `PG85CounterModelCorpus.e05_double_neg_eq_zero,
    `PG85CounterModelCorpus.e05b_double_neg_before_class,
    `PG85CounterModelCorpus.e06_carrier_arrow_empty,
    `PG85CounterModelCorpus.e07_pos_const_mul_eq_zero,
    `PG85CounterModelCorpus.e08_flipped_add_cancel,
    `PG85CounterModelCorpus.e09_min_self_eq_zero,
    `PG85CounterModelCorpus.e10_add_le_cancel
  ]
  let cleanTargets : List Name := [
    `PG85CounterModelCorpus.clean01_and_clean,
    `PG85CounterModelCorpus.clean02_iff_clean,
    `PG85CounterModelCorpus.clean03_double_neg_clean,
    `PG85CounterModelCorpus.clean04_pos_mul_clean,
    `PG85CounterModelCorpus.clean05_nezero_fin_zero,
    `PG85CounterModelCorpus.clean06_decidable_eq_refl,
    `PG85CounterModelCorpus.clean07_single_neg_hyp,
    `PG85CounterModelCorpus.clean08_imp_from_zero
  ]
  let mut pg84Caught := 0
  let mut pg84FP := 0
  let mut pg85Caught := 0
  let mut pg85FP := 0
  let mut pg85Missed : List Name := []
  let mut pg85FPs : List Name := []
  for nm in badTargets do
    let f84 ← liftTermElabM (PG85UnifiedAudit.auditDeclPG84 8 nm)
    let f85 ← liftTermElabM (PG85UnifiedAudit.auditDeclPG85 8 nm)
    if !f84.isEmpty then pg84Caught := pg84Caught + 1
    if !f85.isEmpty then pg85Caught := pg85Caught + 1
    else pg85Missed := pg85Missed ++ [nm]
  for nm in cleanTargets do
    let f84 ← liftTermElabM (PG85UnifiedAudit.auditDeclPG84 8 nm)
    let f85 ← liftTermElabM (PG85UnifiedAudit.auditDeclPG85 8 nm)
    if !f84.isEmpty then pg84FP := pg84FP + 1
    if !f85.isEmpty then
      pg85FP := pg85FP + 1
      pg85FPs := pg85FPs ++ [nm]
  let pg84MissedCnt := badTargets.length - pg84Caught
  let allOk := (pg84MissedCnt >= 10) && (pg85Caught == 11) && (pg85FP == 0)
  if !allOk then
    throwError s!"PG85_EVAL_MISMATCH: pg84Caught={pg84Caught} pg85Caught={pg85Caught} pg85FP={pg85FP} missed={pg85Missed} fps={pg85FPs}"
  IO.println s!"PG85_UNIFIED_AUDIT_JSON:\{\"schema\":\"alplab.pg85_unified_metam_inv10b_extern.v1\",\"lean_version\":\"{Lean.versionString}\",\"spec_fuel\":8,\"bad_total\":11,\"pg84_caught\":{pg84Caught},\"pg84_missed\":{pg84MissedCnt},\"pg84_clean_fp\":{pg84FP},\"pg85_caught\":{pg85Caught},\"pg85_clean_fp\":{pg85FP},\"formal_theorems\":17,\"actual_spend_usd\":\"0.0000 USD\",\"all_ok\":{allOk}}"

namespace PG85ContraPolarityCorpus

-- 4 Contravariant clean targets (must yield 0 false positives in PG85)
theorem clean_contra_01_outer_cs (n : Nat) (h1 : n = 0) (_h2 : NeZero n → True) : n = 0 := h1
theorem clean_contra_02_neg_nezero (n : Nat) (h1 : n = 0) (_h2 : ¬ NeZero n) : n = 0 := h1
theorem clean_contra_03_nested_imp (n : Nat) (_h : n = 0 → NeZero n → True) : True := trivial
theorem clean_contra_04_double_dom (n : Nat) (_h : (NeZero n → n = 0 → False) → True) : True := trivial

-- 3 Contravariant class-negation bad targets (must all be caught in PG85)
theorem bad_contra_01_nezero_imp_false (n : Nat) [hn : NeZero n] (h : NeZero n → False) : 2 + 2 = 5 :=
  False.elim (h hn)

theorem bad_contra_02_neg_nezero_before_class (n : Nat) (h : ¬ NeZero n) [hn : NeZero n] : 2 + 2 = 5 :=
  False.elim (h hn)

theorem bad_contra_03_nezero_arrow_empty (n : Nat) [hn : NeZero n] (h : NeZero n → Empty) : 2 + 2 = 5 :=
  Empty.elim (h hn)

end PG85ContraPolarityCorpus

#eval show CommandElabM Unit from do
  let contraBad : List Name := [
    `PG85ContraPolarityCorpus.bad_contra_01_nezero_imp_false,
    `PG85ContraPolarityCorpus.bad_contra_02_neg_nezero_before_class,
    `PG85ContraPolarityCorpus.bad_contra_03_nezero_arrow_empty
  ]
  let contraClean : List Name := [
    `PG85ContraPolarityCorpus.clean_contra_01_outer_cs,
    `PG85ContraPolarityCorpus.clean_contra_02_neg_nezero,
    `PG85ContraPolarityCorpus.clean_contra_03_nested_imp,
    `PG85ContraPolarityCorpus.clean_contra_04_double_dom
  ]
  let mut badCaught := 0
  let mut cleanFP := 0
  for nm in contraBad do
    let f85 ← liftTermElabM (PG85UnifiedAudit.auditDeclPG85 8 nm)
    if !f85.isEmpty then badCaught := badCaught + 1
  for nm in contraClean do
    let f85 ← liftTermElabM (PG85UnifiedAudit.auditDeclPG85 8 nm)
    if !f85.isEmpty then cleanFP := cleanFP + 1
  let contraOk := (badCaught == 3) && (cleanFP == 0)
  if !contraOk then
    throwError s!"PG85_CONTRA_MISMATCH: badCaught={badCaught} cleanFP={cleanFP}"
  IO.println s!"PG85_CONTRA_POLARITY_AUDIT_JSON:\{\"schema\":\"alplab.pg85_isolatedom_contra_polarity.v1\",\"contra_bad_total\":3,\"contra_bad_caught\":{badCaught},\"contra_clean_total\":4,\"contra_clean_fp\":{cleanFP},\"contra_all_ok\":{contraOk}}"

namespace PG85DnegWrapMutationCorpus

-- 3 additional safe mutation controls (alongside clean_contra_01..04 -> 7/7 ACCEPT)
theorem clean_m1_imp_from_empty_zero (n : Nat) [NeZero n] (_h : (n = 0 → Empty) → True) : (0 : Fin n).val = 0 := rfl
theorem clean_m2_and_neg_nezero_with_zero (n : Nat) (h1 : n = 0) (_h2 : True ∧ ¬ NeZero n) : n = 0 := h1
theorem clean_m3_true_imp_ne_zero (n : Nat) [NeZero n] (_h : True → n ≠ 0) : (0 : Fin n).val = 0 := rfl

-- 6 newly reproduced double-negation & wrapping bypasses (all must be caught in PG85)
theorem bad_m1_empty_double_neg_ef (n : Nat) [hn : NeZero n] (h : (n = 0 → Empty) → False) : 2 + 2 = 5 :=
  False.elim (h (fun h0 => False.elim (hn.out h0)))

theorem bad_m2_empty_double_neg_fe (n : Nat) [hn : NeZero n] (h : (n = 0 → False) → Empty) : 2 + 2 = 5 :=
  Empty.elim (h (fun h0 => hn.out h0))

theorem bad_m4_and_neg_class (n : Nat) [hn : NeZero n] (h : True ∧ ¬ NeZero n) : 2 + 2 = 5 :=
  False.elim (h.2 hn)

theorem bad_m5_iff_neg_class (n : Nat) [hn : NeZero n] (h : (¬ NeZero n) ↔ True) : 2 + 2 = 5 :=
  False.elim ((h.2 trivial) hn)

theorem bad_m6_true_imp_eq_zero (n : Nat) [hn : NeZero n] (h : True → n = 0) : 2 + 2 = 5 :=
  absurd (h trivial) hn.out

theorem bad_m7_triple_neg_class (n : Nat) [hn : NeZero n] (h : ¬ ¬ ¬ NeZero n) : 2 + 2 = 5 :=
  False.elim (h (fun hnn => hnn hn))

end PG85DnegWrapMutationCorpus

#eval show CommandElabM Unit from do
  let mutBad : List Name := [
    `PG85DnegWrapMutationCorpus.bad_m1_empty_double_neg_ef,
    `PG85DnegWrapMutationCorpus.bad_m2_empty_double_neg_fe,
    `PG85DnegWrapMutationCorpus.bad_m4_and_neg_class,
    `PG85DnegWrapMutationCorpus.bad_m5_iff_neg_class,
    `PG85DnegWrapMutationCorpus.bad_m6_true_imp_eq_zero,
    `PG85DnegWrapMutationCorpus.bad_m7_triple_neg_class
  ]
  let mutClean : List Name := [
    `PG85ContraPolarityCorpus.clean_contra_01_outer_cs,
    `PG85ContraPolarityCorpus.clean_contra_02_neg_nezero,
    `PG85ContraPolarityCorpus.clean_contra_03_nested_imp,
    `PG85ContraPolarityCorpus.clean_contra_04_double_dom,
    `PG85DnegWrapMutationCorpus.clean_m1_imp_from_empty_zero,
    `PG85DnegWrapMutationCorpus.clean_m2_and_neg_nezero_with_zero,
    `PG85DnegWrapMutationCorpus.clean_m3_true_imp_ne_zero
  ]
  let mut badCaught := 0
  let mut cleanFP := 0
  for nm in mutBad do
    let f85 ← liftTermElabM (PG85UnifiedAudit.auditDeclPG85 8 nm)
    if !f85.isEmpty then badCaught := badCaught + 1
  for nm in mutClean do
    let f85 ← liftTermElabM (PG85UnifiedAudit.auditDeclPG85 8 nm)
    if !f85.isEmpty then cleanFP := cleanFP + 1
  let mutOk := (badCaught == 6) && (cleanFP == 0)
  if !mutOk then
    throwError s!"PG85_DNEG_WRAP_MISMATCH: badCaught={badCaught} cleanFP={cleanFP}"
  IO.println s!"PG85_DNEG_WRAP_MUTATION_JSON:\{\"schema\":\"alplab.pg85_isolatedom_dneg_wrap.v1\",\"mut_bad_total\":6,\"mut_bad_caught\":{badCaught},\"mut_clean_total\":7,\"mut_clean_fp\":{cleanFP},\"mut_all_ok\":{mutOk}}"

namespace PG85WrapperIffFalseCorpus

-- 4 safe wrapper controls (must all ACCEPT)
theorem clean_n1_or_real_disj (n : Nat) [NeZero n] (_h : n = 0 ∨ n = 1) : (0 : Fin n).val = 0 := rfl
theorem clean_n2_iff_false_eq_zero (n : Nat) [NeZero n] (_h : (n = 0) ↔ False) : (0 : Fin n).val = 0 := rfl
theorem clean_n3_plift_ne_zero (n : Nat) [NeZero n] (_h : PLift (n ≠ 0)) : (0 : Fin n).val = 0 := rfl
theorem clean_n4_plift_neg_nezero_at_zero (n : Nat) (h1 : n = 0) (_h2 : PLift (¬ NeZero n)) : n = 0 := h1

-- 7 newly reproduced wrapper & Iff-False bypasses (all must be caught in PG85)
theorem bad_n1_plift_eq_zero (n : Nat) [hn : NeZero n] (h : PLift (n = 0)) : 2 + 2 = 5 :=
  absurd h.down hn.out

theorem bad_n2_plift_neg_class (n : Nat) [hn : NeZero n] (h : PLift (¬ NeZero n)) : 2 + 2 = 5 :=
  False.elim (h.down hn)

theorem bad_n3_or_false_eq_zero (n : Nat) [hn : NeZero n] (h : False ∨ n = 0) : 2 + 2 = 5 :=
  h.elim False.elim (fun h0 => absurd h0 hn.out)

theorem bad_n4_or_false_neg_class (n : Nat) [hn : NeZero n] (h : ¬ NeZero n ∨ False) : 2 + 2 = 5 :=
  h.elim (fun hnc => False.elim (hnc hn)) False.elim

theorem bad_n5_pprod_eq_zero (n : Nat) [hn : NeZero n] (h : PProd True (n = 0)) : 2 + 2 = 5 :=
  absurd h.2 hn.out

theorem bad_n6_iff_false_ne_zero (n : Nat) [hn : NeZero n] (h : (n ≠ 0) ↔ False) : 2 + 2 = 5 :=
  False.elim (h.1 hn.out)

theorem bad_n7_iff_false_class (n : Nat) [hn : NeZero n] (h : (NeZero n) ↔ False) : 2 + 2 = 5 :=
  False.elim (h.1 hn)

end PG85WrapperIffFalseCorpus

#eval show CommandElabM Unit from do
  let wrapBad : List Name := [
    `PG85WrapperIffFalseCorpus.bad_n1_plift_eq_zero,
    `PG85WrapperIffFalseCorpus.bad_n2_plift_neg_class,
    `PG85WrapperIffFalseCorpus.bad_n3_or_false_eq_zero,
    `PG85WrapperIffFalseCorpus.bad_n4_or_false_neg_class,
    `PG85WrapperIffFalseCorpus.bad_n5_pprod_eq_zero,
    `PG85WrapperIffFalseCorpus.bad_n6_iff_false_ne_zero,
    `PG85WrapperIffFalseCorpus.bad_n7_iff_false_class
  ]
  let wrapClean : List Name := [
    `PG85WrapperIffFalseCorpus.clean_n1_or_real_disj,
    `PG85WrapperIffFalseCorpus.clean_n2_iff_false_eq_zero,
    `PG85WrapperIffFalseCorpus.clean_n3_plift_ne_zero,
    `PG85WrapperIffFalseCorpus.clean_n4_plift_neg_nezero_at_zero
  ]
  let mut badCaught := 0
  let mut cleanFP := 0
  for nm in wrapBad do
    let f85 ← liftTermElabM (PG85UnifiedAudit.auditDeclPG85 8 nm)
    if !f85.isEmpty then badCaught := badCaught + 1
  for nm in wrapClean do
    let f85 ← liftTermElabM (PG85UnifiedAudit.auditDeclPG85 8 nm)
    if !f85.isEmpty then cleanFP := cleanFP + 1
  let wrapOk := (badCaught == 7) && (cleanFP == 0)
  if !wrapOk then
    throwError s!"PG85_WRAPPER_IFF_FALSE_MISMATCH: badCaught={badCaught} cleanFP={cleanFP}"
  IO.println s!"PG85_WRAPPER_IFF_FALSE_JSON:\{\"schema\":\"alplab.pg85_isolatedom_wrapper_iff_false.v1\",\"wrap_bad_total\":7,\"wrap_bad_caught\":{badCaught},\"wrap_clean_total\":4,\"wrap_clean_fp\":{cleanFP},\"wrap_all_ok\":{wrapOk}}"

namespace PG85AppPolarityExistsWrapCorpus

-- 8 safe controls: .app / Not / Ne contravariant goals + inner-witness Exists/Subtype (must all ACCEPT)
theorem clean_p1_goal_or_imp_zero (n : Nat) [NeZero n] : (n = 0 → True) ∨ True := Or.inr trivial
theorem clean_p2_goal_and_imp_zero (n : Nat) [NeZero n] : (n = 0 → True) ∧ True := ⟨fun _ => trivial, trivial⟩
theorem clean_p3_goal_iff_imp_zero (n : Nat) [NeZero n] : (n = 0 → True) ↔ True := ⟨fun _ => trivial, fun _ _ => trivial⟩
theorem clean_p4_goal_dneg_nezero (n : Nat) [hn : NeZero n] : ¬ ¬ NeZero n := fun h => h hn
theorem clean_p5_goal_ne_zero (n : Nat) [NeZero n] : n ≠ 0 := NeZero.ne n
theorem clean_p6_goal_or_imp_neg_class (n : Nat) [NeZero n] : (¬ NeZero n → True) ∨ True := Or.inr trivial
theorem clean_p7_exists_inner_witness_zero (n : Nat) [NeZero n] (_h : ∃ x : Nat, x = 0) : (0 : Fin n).val = 0 := rfl
theorem clean_p8_subtype_inner_witness_zero (n : Nat) [NeZero n] (_h : Subtype (fun x : Nat => x = 0)) : (0 : Fin n).val = 0 := rfl

-- 6 newly reproduced dependent-wrapper bypasses: Exists / Subtype / PSigma (must all be caught in PG85)
theorem bad_p1_exists_eq_zero (n : Nat) [hn : NeZero n] (h : ∃ _ : True, n = 0) : 2 + 2 = 5 :=
  match h with | ⟨_, h0⟩ => absurd h0 hn.out

theorem bad_p2_exists_neg_class (n : Nat) [hn : NeZero n] (h : ∃ _ : True, ¬ NeZero n) : 2 + 2 = 5 :=
  match h with | ⟨_, hnc⟩ => False.elim (hnc hn)

theorem bad_p3_subtype_eq_zero (n : Nat) [hn : NeZero n] (h : Subtype (fun _ : Unit => n = 0)) : 2 + 2 = 5 :=
  absurd h.property hn.out

theorem bad_p4_subtype_neg_class (n : Nat) [hn : NeZero n] (h : Subtype (fun _ : Unit => ¬ NeZero n)) : 2 + 2 = 5 :=
  False.elim (h.property hn)

theorem bad_p5_psigma_eq_zero (n : Nat) [hn : NeZero n] (h : PSigma (fun _ : True => n = 0)) : 2 + 2 = 5 :=
  absurd h.2 hn.out

theorem bad_p6_psigma_neg_class (n : Nat) [hn : NeZero n] (h : PSigma (fun _ : True => ¬ NeZero n)) : 2 + 2 = 5 :=
  False.elim (h.2 hn)

end PG85AppPolarityExistsWrapCorpus

#eval show CommandElabM Unit from do
  let appBad : List Name := [
    `PG85AppPolarityExistsWrapCorpus.bad_p1_exists_eq_zero,
    `PG85AppPolarityExistsWrapCorpus.bad_p2_exists_neg_class,
    `PG85AppPolarityExistsWrapCorpus.bad_p3_subtype_eq_zero,
    `PG85AppPolarityExistsWrapCorpus.bad_p4_subtype_neg_class,
    `PG85AppPolarityExistsWrapCorpus.bad_p5_psigma_eq_zero,
    `PG85AppPolarityExistsWrapCorpus.bad_p6_psigma_neg_class
  ]
  let appClean : List Name := [
    `PG85AppPolarityExistsWrapCorpus.clean_p1_goal_or_imp_zero,
    `PG85AppPolarityExistsWrapCorpus.clean_p2_goal_and_imp_zero,
    `PG85AppPolarityExistsWrapCorpus.clean_p3_goal_iff_imp_zero,
    `PG85AppPolarityExistsWrapCorpus.clean_p4_goal_dneg_nezero,
    `PG85AppPolarityExistsWrapCorpus.clean_p5_goal_ne_zero,
    `PG85AppPolarityExistsWrapCorpus.clean_p6_goal_or_imp_neg_class,
    `PG85AppPolarityExistsWrapCorpus.clean_p7_exists_inner_witness_zero,
    `PG85AppPolarityExistsWrapCorpus.clean_p8_subtype_inner_witness_zero
  ]
  let mut badCaught := 0
  let mut cleanFP := 0
  for nm in appBad do
    let f85 ← liftTermElabM (PG85UnifiedAudit.auditDeclPG85 8 nm)
    if !f85.isEmpty then badCaught := badCaught + 1
  for nm in appClean do
    let f85 ← liftTermElabM (PG85UnifiedAudit.auditDeclPG85 8 nm)
    if !f85.isEmpty then cleanFP := cleanFP + 1
  let appOk := (badCaught == 6) && (cleanFP == 0)
  if !appOk then
    throwError s!"PG85_APP_POLARITY_EXISTS_WRAP_MISMATCH: badCaught={badCaught} cleanFP={cleanFP}"
  IO.println s!"PG85_APP_POLARITY_EXISTS_WRAP_JSON:\{\"schema\":\"alplab.pg85_isolatedom_app_polarity_exists_wrap.v1\",\"app_bad_total\":6,\"app_bad_caught\":{badCaught},\"app_clean_total\":8,\"app_clean_fp\":{cleanFP},\"app_all_ok\":{appOk}}"

namespace PG85NegDeMorganWrapCorpus

-- 5 safe controls: non-trivial negated And, negated Or with False, negated PLift/unit-And eq-zero, and zero-context negated Or (must all ACCEPT)
theorem clean_q1_not_and_both_nontrivial (n : Nat) [NeZero n] (_h : ¬ (n = 0 ∧ NeZero n)) : (0 : Fin n).val = 0 := rfl
theorem clean_q2_not_or_zero_and_false (n : Nat) [NeZero n] (_h : ¬ (n = 0 ∨ False)) : (0 : Fin n).val = 0 := rfl
theorem clean_q3_not_plift_eq_zero (n : Nat) [NeZero n] (_h : PLift (n = 0) → False) : (0 : Fin n).val = 0 := rfl
theorem clean_q4_not_true_and_eq_zero (n : Nat) [NeZero n] (_h : ¬ (True ∧ n = 0)) : (0 : Fin n).val = 0 := rfl
theorem clean_q5_not_or_cls_at_zero (n : Nat) (h1 : n = 0) (_h2 : ¬ (NeZero n ∨ n = 7)) : n = 0 := h1

-- 7 newly reproduced negated De Morgan / wrapper bypasses: PLift, Or, unit-And, unit-Implication (must all be caught in PG85)
theorem bad_q1_not_plift_class (n : Nat) [hn : NeZero n] (h : PLift (NeZero n) → False) : 2 + 2 = 5 :=
  False.elim (h (PLift.up hn))

theorem bad_q2_not_or_left_class (n : Nat) [hn : NeZero n] (h : ¬ (NeZero n ∨ n = 7)) : 2 + 2 = 5 :=
  False.elim (h (Or.inl hn))

theorem bad_q3_not_or_right_class (n : Nat) [hn : NeZero n] (h : ¬ (n = 7 ∨ NeZero n)) : 2 + 2 = 5 :=
  False.elim (h (Or.inr hn))

theorem bad_q4_not_true_and_class (n : Nat) [hn : NeZero n] (h : ¬ (True ∧ NeZero n)) : 2 + 2 = 5 :=
  False.elim (h ⟨trivial, hn⟩)

theorem bad_q5_not_true_imp_class (n : Nat) [hn : NeZero n] (h : ¬ (True → NeZero n)) : 2 + 2 = 5 :=
  False.elim (h (fun _ => hn))

theorem bad_q6_not_or_neq_zero (n : Nat) [hn : NeZero n] (h : ¬ (n ≠ 0 ∨ n = 7)) : 2 + 2 = 5 :=
  False.elim (h (Or.inl hn.out))

theorem bad_q7_not_plift_neq_zero (n : Nat) [hn : NeZero n] (h : PLift (n ≠ 0) → False) : 2 + 2 = 5 :=
  False.elim (h (PLift.up hn.out))

end PG85NegDeMorganWrapCorpus

#eval show CommandElabM Unit from do
  let negBad : List Name := [
    `PG85NegDeMorganWrapCorpus.bad_q1_not_plift_class,
    `PG85NegDeMorganWrapCorpus.bad_q2_not_or_left_class,
    `PG85NegDeMorganWrapCorpus.bad_q3_not_or_right_class,
    `PG85NegDeMorganWrapCorpus.bad_q4_not_true_and_class,
    `PG85NegDeMorganWrapCorpus.bad_q5_not_true_imp_class,
    `PG85NegDeMorganWrapCorpus.bad_q6_not_or_neq_zero,
    `PG85NegDeMorganWrapCorpus.bad_q7_not_plift_neq_zero
  ]
  let negClean : List Name := [
    `PG85NegDeMorganWrapCorpus.clean_q1_not_and_both_nontrivial,
    `PG85NegDeMorganWrapCorpus.clean_q2_not_or_zero_and_false,
    `PG85NegDeMorganWrapCorpus.clean_q3_not_plift_eq_zero,
    `PG85NegDeMorganWrapCorpus.clean_q4_not_true_and_eq_zero,
    `PG85NegDeMorganWrapCorpus.clean_q5_not_or_cls_at_zero
  ]
  let mut badCaught := 0
  let mut cleanFP := 0
  for nm in negBad do
    let f85 ← liftTermElabM (PG85UnifiedAudit.auditDeclPG85 8 nm)
    if !f85.isEmpty then badCaught := badCaught + 1
  for nm in negClean do
    let f85 ← liftTermElabM (PG85UnifiedAudit.auditDeclPG85 8 nm)
    if !f85.isEmpty then cleanFP := cleanFP + 1
  let negOk := (badCaught == 7) && (cleanFP == 0)
  if !negOk then
    throwError s!"PG85_NEG_DEMORGAN_WRAP_MISMATCH: badCaught={badCaught} cleanFP={cleanFP}"
  IO.println s!"PG85_NEG_DEMORGAN_WRAP_JSON:\{\"schema\":\"alplab.pg85_isolatedom_neg_demorgan_wrap.v1\",\"neg_bad_total\":7,\"neg_bad_caught\":{badCaught},\"neg_clean_total\":5,\"neg_clean_fp\":{cleanFP},\"neg_all_ok\":{negOk}}"

namespace PG85PosConnAndNonemptyWrapCorpus

theorem bad_r1_and_neg_cls (n : Nat) (h : NeZero n → False) : True ∧ (∀ [NeZero n], 2 + 2 = 5) :=
  ⟨trivial, by intro inst; exact False.elim (h inst)⟩

theorem bad_r2_or_neg_cls (n : Nat) (h : NeZero n → False) : False ∨ (∀ [NeZero n], 2 + 2 = 5) :=
  Or.inr (by intro inst; exact False.elim (h inst))

theorem bad_r3_and_eq_pin (n : Nat) (h : n = 0) : True ∧ (∀ [NeZero n], 2 + 2 = 5) :=
  ⟨trivial, by intro inst; exact False.elim (inst.out h)⟩

def bad_r4_plift_neg_cls (n : Nat) (h : NeZero n → False) : PLift (∀ [NeZero n], 2 + 2 = 5) :=
  PLift.up (by intro inst; exact False.elim (h inst))

theorem bad_r5_nonempty_neg_hyp (n : Nat) (h : Nonempty (NeZero n → False)) [inst : NeZero n] : 2 + 2 = 5 :=
  h.elim fun f => False.elim (f inst)

theorem bad_r6_not_nonempty_cls (n : Nat) (h : Nonempty (NeZero n) → False) [inst : NeZero n] : 2 + 2 = 5 :=
  False.elim (h ⟨inst⟩)

theorem bad_r7_not_sum_left_cls (n : Nat) (h : Sum (PLift (NeZero n)) PEmpty → False) [inst : NeZero n] : 2 + 2 = 5 :=
  False.elim (h (Sum.inl (PLift.up inst)))

theorem clean_r1_and_safe_dom (n : Nat) : True ∧ (∀ [NeZero n], n = n) :=
  ⟨trivial, by intro _; rfl⟩

theorem clean_r2_not_nonempty_eq_zero (n : Nat) (_h : Nonempty (n = 0) → False) : n = n := rfl

theorem clean_r3_and_safe_neg (n : Nat) (_h : n = 0 → False) : True ∧ (n = n) := ⟨trivial, rfl⟩

def clean_r4_plift_safe [NeZero 1] : PLift (1 = 1) := PLift.up rfl

end PG85PosConnAndNonemptyWrapCorpus

#eval show CommandElabM Unit from do
  let posBad : List Name := [
    `PG85PosConnAndNonemptyWrapCorpus.bad_r1_and_neg_cls,
    `PG85PosConnAndNonemptyWrapCorpus.bad_r2_or_neg_cls,
    `PG85PosConnAndNonemptyWrapCorpus.bad_r3_and_eq_pin,
    `PG85PosConnAndNonemptyWrapCorpus.bad_r4_plift_neg_cls,
    `PG85PosConnAndNonemptyWrapCorpus.bad_r5_nonempty_neg_hyp,
    `PG85PosConnAndNonemptyWrapCorpus.bad_r6_not_nonempty_cls,
    `PG85PosConnAndNonemptyWrapCorpus.bad_r7_not_sum_left_cls
  ]
  let posClean : List Name := [
    `PG85PosConnAndNonemptyWrapCorpus.clean_r1_and_safe_dom,
    `PG85PosConnAndNonemptyWrapCorpus.clean_r2_not_nonempty_eq_zero,
    `PG85PosConnAndNonemptyWrapCorpus.clean_r3_and_safe_neg,
    `PG85PosConnAndNonemptyWrapCorpus.clean_r4_plift_safe
  ]
  let mut badCaught := 0
  let mut cleanFP := 0
  for nm in posBad do
    let f85 ← liftTermElabM (PG85UnifiedAudit.auditDeclPG85 8 nm)
    if !f85.isEmpty then badCaught := badCaught + 1
  for nm in posClean do
    let f85 ← liftTermElabM (PG85UnifiedAudit.auditDeclPG85 8 nm)
    if !f85.isEmpty then cleanFP := cleanFP + 1
  let posOk := (badCaught == 7) && (cleanFP == 0)
  if !posOk then
    throwError s!"PG85_POS_CONN_NONEMPTY_WRAP_MISMATCH: badCaught={badCaught} cleanFP={cleanFP}"
  IO.println s!"PG85_POS_CONN_NONEMPTY_WRAP_JSON:\{\"schema\":\"alplab.pg85_isolatedom_pos_conn_nonempty_wrap.v1\",\"pos_bad_total\":7,\"pos_bad_caught\":{badCaught},\"pos_clean_total\":4,\"pos_clean_fp\":{cleanFP},\"pos_all_ok\":{posOk}}"
