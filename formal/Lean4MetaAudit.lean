import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Lean.Data.Json

/-!
# Lean4MetaAudit
Konu: KONU-3-LEAN4-META-DENETIM | Paket: SAAT-mahokardas1-202612051320 (FLEX-202612051525-54EB07)

KANITLANAN (DOGRULANAN KAPSAM):
- Bu modul genel bir matematiksel teorem iddiasi degil, Lean 4 `CoreM` ve `MetaM` uzerinde
  calisan deterministik bir statik meta-denetim aracidir.
- Verilen her bildirim (`Name`) icin gecisli aksiyomlari (`Lean.collectAxioms`), `Not`/`Ne`
  korumali teleskop baglayicilarini (`peelTheoremTelescope`), bos alanlari (`Empty`, `PEmpty`,
  `Fin 0` dahil definitional `Fin n` with `n = 0`), sonlu alan kisitlarini, `True` sabitine
  indirgenen bozuk tanimlari, dongusel hipotezleri, Lean 4.36.0 `._native.native_decide.ax_`
  ve klasik `Lean.ofReduceBool`/`Lean.trustCompiler` derleyici guveni aksiyomlarini, ve kapali
  `Decidable` celiskili onculleri denetleyerek tek satirlik JSON telemetrisi (`#meta_audit_json`)
  ve derleme-ani iddia kapisi (`#assert_audit_verdict`) uretir.

KANITLANMAYAN (KAPSAM DISI VE SINIRLILIKLAR):
- Derlenmis `.olean` dosyalarinin dis bellek manipulasyonunu tek basina denetlemez; bu katman
  icin ayri bir islemde `lean4checker --fresh` calistirilmalidir.
- Acik degisken iceren keyfi celiskili hipotezlerin (`P x` oyle ki `P x -> False`) tamami
  genel durumda karar verilemez oldugundan yalnizca `False`, bos tipler (`Empty`, `PEmpty`,
  `Fin 0`), kapali `Decidable` yanlis onculler ve dogrudan `P` ile `Not P` ciftleri yakalanir.
-/

namespace AlpLab.MetaAudit

open Lean Meta Elab Command

/-- Standart matematiksel Lean 4 aksiyomlari. -/
def standardAxioms : List Name :=
  [``propext, ``Quot.sound, ``Classical.choice]

/-- Klasik `native_decide` / derleyici degerlendirmesine guvenen aksiyomlar. -/
def compilerTrustAxioms : List Name :=
  [`Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler]

/-- Lean 4.36.0'da `native_decide` bildirim bazli `._native.native_decide.ax_*` aksiyomu uretir. -/
def isCompilerTrustAxiom (ax : Name) : Bool :=
  compilerTrustAxioms.contains ax ||
  (ax.toString.splitOn "._native.native_decide.ax_").length > 1 ||
  (ax.toString.splitOn "._native.decide.ax_").length > 1

/-- Bos veri turleri (`Empty`, `PEmpty`, `Fin 0`): parametre olarak gecildiginde teoremi bos (vacuous) kilar. -/
def isEmptyDataDomain (ty : Expr) : MetaM Bool := do
  let tyWhnf ← whnf ty
  match tyWhnf.getAppFn, tyWhnf.getAppArgs.toList with
  | .const fnName _, args =>
    if fnName == ``Empty || fnName == ``PEmpty then
      return true
    else if fnName == ``Fin then
      match args with
      | [nExpr] =>
        if !nExpr.hasFVar then
          withoutModifyingState <| isDefEq nExpr (mkNatLit 0)
        else
          return false
      | _ => return false
    else
      return false
  | _, _ => return false

/-- Bos olmayan sonlu elemanli veri turleri. -/
def isFiniteDataDomain (ty : Expr) : Bool :=
  match ty.getAppFn with
  | .const fnName _ =>
    fnName == ``Fin || fnName == ``Bool || fnName == ``Unit ||
    fnName == ``PUnit || fnName == ``UInt8 || fnName == ``UInt16 ||
    fnName == ``UInt32 || fnName == ``UInt64
  | _ => false

/-- Ust sinir esitsizliginin sol tarafindaki yerel degiskeni (`n` veya `Nat.succ n`) cikarir. -/
partial def extractHeadFVar? (e : Expr) : Option FVarId :=
  match e with
  | .fvar fvId => some fvId
  | .app fn arg =>
    if fn.isConstOf ``Nat.succ then extractHeadFVar? arg else none
  | _ => none

/-- `n < K` veya `n <= K` seklinde kapali ust sinir tasiyan ifadelerden `n` degiskenini bulur. -/
def upperBoundedFVar? (e : Expr) : Option FVarId :=
  match e.getAppFn, e.getAppArgs.toList with
  | .const `LT.lt _, [_, _, lhs, rhs] =>
    if !rhs.hasFVar then extractHeadFVar? lhs else none
  | .const `LE.le _, [_, _, lhs, rhs] =>
    if !rhs.hasFVar then extractHeadFVar? lhs else none
  | .const `Nat.lt _, [lhs, rhs] =>
    if !rhs.hasFVar then extractHeadFVar? lhs else none
  | .const `Nat.le _, [lhs, rhs] =>
    if !rhs.hasFVar then extractHeadFVar? lhs else none
  | _, _ => none

/-- Ifade icinde bagimli evrensel niceleyici (`forall x : A, B x`) olup olmadigini kontrol eder. -/
def hasDependentForall : Expr -> Bool
  | .forallE _ d b _ => b.hasLooseBVars || hasDependentForall d || hasDependentForall b
  | .app f a         => hasDependentForall f || hasDependentForall a
  | .lam _ d b _     => hasDependentForall d || hasDependentForall b
  | .letE _ t v b _  => hasDependentForall t || hasDependentForall v || hasDependentForall b
  | .mdata _ e       => hasDependentForall e
  | .proj _ _ e      => hasDependentForall e
  | _                => false

/-- `Not` (`¬ P`) ve `Ne` (`a ≠ b`) hedeflerini hipotez olarak acmadan teleskopu soyar. -/
partial def peelTheoremTelescope (type : Expr) (acc : Array Expr := #[])
    (k : Array Expr -> Expr -> MetaM α) : MetaM α := do
  if type.isAppOf ``Not || type.isAppOf ``Ne then
    k acc type
  else
    match type with
    | .forallE nm dom bod bi =>
      withLocalDecl nm bi dom fun fvar =>
        peelTheoremTelescope (bod.instantiate1 fvar) (acc.push fvar) k
    | _ =>
      let typeWhnf ← whnfD type
      if typeWhnf.isAppOf ``Not || typeWhnf.isAppOf ``Ne then
        k acc type
      else
        match typeWhnf with
        | .forallE nm dom bod bi =>
          withLocalDecl nm bi dom fun fvar =>
            peelTheoremTelescope (bod.instantiate1 fvar) (acc.push fvar) k
        | _ =>
          k acc type

/-- Kapali ve karar verilebilir bir onermenin (`10 < 5` gibi) `false` olup olmadigini test eder. -/
def isGroundFalseProp (p : Expr) : MetaM Bool := do
  let pWhnf ← whnf p
  if pWhnf.isConstOf ``False then
    return true
  if !p.hasFVar then
    try
      withoutModifyingState do
        let decExpr ← mkDecide p
        let reduced ← whnf decExpr
        return reduced.isConstOf ``Bool.false
    catch _ =>
      return false
  else
    return false

/-- Iki hipotezin dogrudan `P` ve `¬ P` (`P -> False`) celiskisi tasiyip tasimadigini kontrol eder. -/
def areContradictoryPair (p1 p2 : Expr) : MetaM Bool := do
  withoutModifyingState do
    let negP1 := mkApp (mkConst ``Not) p1
    if (← isDefEq p2 negP1) then
      return true
    let negP2 := mkApp (mkConst ``Not) p2
    isDefEq p1 negP2

def classifyConstantKind (ci : ConstantInfo) : String :=
  match ci with
  | .thmInfo _    => "theorem"
  | .defnInfo _   => "def"
  | .axiomInfo _  => "axiom"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _   => "constructor"
  | .recInfo _    => "recursor"
  | .quotInfo _   => "quot"

structure AuditReport where
  declName            : Name
  declKind            : String
  hasSorryAx          : Bool
  compilerAxioms      : List Name
  nonStandardAxioms   : List Name
  standardAxiomsUsed  : List Name
  unboundedParamCount : Nat
  instHypCount        : Nat
  explicitPropHyps    : List String
  boundedGuardCount   : Nat
  conclusionIsTrivial : Bool
  circularHypFound    : Bool
  vacuousHypFound     : Bool
  verdict             : String
  deriving Repr, Inhabited

def AuditReport.toJsonObj (r : AuditReport) : Json :=
  Json.mkObj [
    ("declName",            toJson r.declName.toString),
    ("declKind",            toJson r.declKind),
    ("hasSorryAx",          toJson r.hasSorryAx),
    ("compilerAxioms",      toJson (r.compilerAxioms.map Name.toString)),
    ("nonStandardAxioms",   toJson (r.nonStandardAxioms.map Name.toString)),
    ("standardAxiomsUsed",  toJson (r.standardAxiomsUsed.map Name.toString)),
    ("unboundedParamCount", toJson r.unboundedParamCount),
    ("instHypCount",        toJson r.instHypCount),
    ("explicitPropHyps",    toJson r.explicitPropHyps),
    ("boundedGuardCount",   toJson r.boundedGuardCount),
    ("conclusionIsTrivial", toJson r.conclusionIsTrivial),
    ("circularHypFound",    toJson r.circularHypFound),
    ("vacuousHypFound",     toJson r.vacuousHypFound),
    ("verdict",             toJson r.verdict)
  ]

/-- Tekil bir Lean 4 bildirimini MetaM uzerinde denetler. -/
def auditDecl (declName : Name) : MetaM AuditReport := do
  let env ← getEnv
  let some ci := env.find? declName
    | throwError "Bildirim ortamda bulunamadi: {declName}"
  let declKind := classifyConstantKind ci
  let allAxioms := (← Lean.collectAxioms declName).toList
  let hasSorryAx := allAxioms.contains ``sorryAx
  let compilerAxioms := allAxioms.filter fun ax => isCompilerTrustAxiom ax
  let standardUsed := allAxioms.filter fun ax => standardAxioms.contains ax
  let nonStandardAxioms := allAxioms.filter fun ax =>
    ax != ``sorryAx && !isCompilerTrustAxiom ax && !standardAxioms.contains ax

  peelTheoremTelescope ci.type #[] fun xs body => do
    let mut unboundedDataVars : Array FVarId := #[]
    let mut natDataVars       : Array FVarId := #[]
    let mut finiteDataCount   : Nat := 0
    let mut instHypCount      : Nat := 0
    let mut propHyps          : Array (Name × Expr) := #[]
    let mut upperBoundedVars  : Array FVarId := #[]
    let mut vacuousHypFound   : Bool := false

    for x in xs do
      let xDecl ← x.fvarId!.getDecl
      let xType := xDecl.type
      if (← isProp xType) then
        if xDecl.binderInfo == .instImplicit then
          instHypCount := instHypCount + 1
        else
          propHyps := propHyps.push (xDecl.userName, xType)
          match upperBoundedFVar? xType with
          | some fvId => upperBoundedVars := upperBoundedVars.push fvId
          | none =>
            let xTypeWhnf ← whnf xType
            match upperBoundedFVar? xTypeWhnf with
            | some fvId => upperBoundedVars := upperBoundedVars.push fvId
            | none => pure ()
      else
        if (← isEmptyDataDomain xType) then
          vacuousHypFound := true
        else
          let xSort ← inferType xType
          if xSort.isSort && !isFiniteDataDomain xType then
            unboundedDataVars := unboundedDataVars.push x.fvarId!
            if xType.isConstOf ``Nat then
              natDataVars := natDataVars.push x.fvarId!
          else if isFiniteDataDomain xType then
            finiteDataCount := finiteDataCount + 1

    let trulyUnboundedCount := (unboundedDataVars.filter fun fv =>
      !(natDataVars.contains fv && upperBoundedVars.contains fv)).size
    let boundedNatCount := (natDataVars.filter fun fv =>
      upperBoundedVars.contains fv).size

    let bodyWhnf ← whnf body
    let conclusionIsTrivial ← withoutModifyingState <|
      isDefEq bodyWhnf (mkConst ``True)

    let mut circularHypFound := false
    for (_, hType) in propHyps do
      if (← withoutModifyingState <| isDefEq hType body) then
        circularHypFound := true
      if (← isGroundFalseProp hType) then
        vacuousHypFound := true

    for i in [0 : propHyps.size] do
      for j in [i + 1 : propHyps.size] do
        let (_, p1) := propHyps[i]!
        let (_, p2) := propHyps[j]!
        if (← areContradictoryPair p1 p2) then
          vacuousHypFound := true

    let nonBoundPropHyps := propHyps.filter fun (_, hType) =>
      (upperBoundedFVar? hType).isNone

    let isPureGroundPoint :=
      xs.isEmpty && !hasDependentForall body && !body.getUsedConstants.contains ``Exists

    let verdict :=
      if declKind == "axiom" || declKind == "opaque" then
        "RED_AKSIYOM_VEYA_OPAQUE"
      else if hasSorryAx then
        "RED_SORRY_AKSIYOMU"
      else if !nonStandardAxioms.isEmpty then
        "RED_STANDART_DISI_AKSIYOM"
      else if conclusionIsTrivial then
        "RED_TANIM_TRIVIAL_TRUE"
      else if circularHypFound then
        "RED_DONGUSEL_HIPOTEZ"
      else if vacuousHypFound then
        "RED_CELISKILI_BOS_HIPOTEZ"
      else if !compilerAxioms.isEmpty then
        "UYARI_DERLEYICI_GUVENI_NATIVE_DECIDE"
      else if trulyUnboundedCount == 0 && (finiteDataCount > 0 || boundedNatCount > 0 || isPureGroundPoint) then
        "UYARI_SONLU_NOKTA_SINAMASI"
      else if !nonBoundPropHyps.isEmpty then
        "UYARI_HIPOTEZLI_TEOREM"
      else
        "GECTI_GENEL_KOSULSUZ"

    let explicitPropLabels ← propHyps.toList.mapM fun (nm, ty) => do
      let fmt ← ppExpr ty
      return s!"{nm} : {fmt}"

    return {
      declName            := declName
      declKind            := declKind
      hasSorryAx          := hasSorryAx
      compilerAxioms      := compilerAxioms
      nonStandardAxioms   := nonStandardAxioms
      standardAxiomsUsed  := standardUsed
      unboundedParamCount := trulyUnboundedCount
      instHypCount        := instHypCount
      explicitPropHyps    := explicitPropLabels
      boundedGuardCount   := boundedNatCount + finiteDataCount
      conclusionIsTrivial := conclusionIsTrivial
      circularHypFound    := circularHypFound
      vacuousHypFound     := vacuousHypFound
      verdict             := verdict
    }

/-- Makine okuyucu CI kapisi icin tek satirlik JSON cikisi uretir. -/
elab "#meta_audit_json " id:ident : command => Command.liftTermElabM do
  let declName ← realizeGlobalConstNoOverload id
  let report ← auditDecl declName
  logInfo m!"META_AUDIT_JSON:{report.toJsonObj.compress}"

/-- Derleme zamaninda beklenen denetim kararini dogrulayan birim test komutu. -/
elab "#assert_audit_verdict " id:ident expected:str : command => Command.liftTermElabM do
  let declName ← realizeGlobalConstNoOverload id
  let report ← auditDecl declName
  let expStr := expected.getString
  if report.verdict != expStr then
    throwError "META_AUDIT_ASSERT_FAIL: {declName} icin beklenen '{expStr}', bulunan '{report.verdict}'"

end AlpLab.MetaAudit
