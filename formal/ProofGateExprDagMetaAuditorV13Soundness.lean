-- SPDX-License-Identifier: MIT
/-!
# ProofGate Lean 4.36.0 Expr DAG Meta-Auditor v1.3 Closure Soundness

Pure-Init Lean 4.36.0 machine-checked soundness proofs closing the five
structural red-team vulnerabilities (`ADV-V13-01` .. `ADV-V13-05`) discovered
on v1.2 (`d2e530f`) and verifying strict dominance of v1.3 over v1.2:

1. `ADV-V13-01`: `INV-06` specification cone traversal over `RecRuleSig.rhs_expr`
   so tampering with a helper referenced inside a recursor reduction rule RHS
   is unconditionally rejected.
2. `ADV-V13-02`: `reachable_sol` inductive-owner closure over constructors and
   recursors (detecting hidden axioms/unsafe/sorryAx inside auxiliary inductive
   constructors) with intra-family cycle exemption that still rejects external
   definition cycles.
3. `ADV-V13-03`: Universe `LParam` declaration hygiene rejecting both undeclared
   `LParam` ghosts and duplicate `levelParams` entries.
4. `ADV-V13-04`: Exact bottom-up O(|V_DAG|) `looseBVarRange` characterization
   (`hasLooseBVar d e = true <-> d < looseBVarRange e` for all expressions `e`
   and binder depths `d`), closing unbound and negative De Bruijn `BVar` escapes.
5. `ADV-V13-05`: Strict `lean4export` v3.1.0 NDJSON stream parsing rejecting
   duplicate declaration shadowing and unknown top-level record tags.

Zero sorry, zero decide, zero custom axioms, zero ASCII-36 characters.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace ProofGateExprDagMetaAuditorV13

/-! ## 1. Pure-Init List & Membership Helpers -/

def listContainsNat : List Nat -> Nat -> Bool
  | [], _ => false
  | x :: xs, target => (x == target) || listContainsNat xs target

def noDupNat : List Nat -> Bool
  | [] => true
  | x :: xs => !(listContainsNat xs x) && noDupNat xs

def maxNat (a b : Nat) : Nat :=
  if a <= b then b else a

theorem maxNat_gt_iff (d a b : Nat) :
    d < maxNat a b ↔ (d < a ∨ d < b) := by
  unfold maxNat
  by_cases h : a <= b
  · simp only [h, ite_true]
    constructor
    · intro hdb
      exact Or.inr hdb
    · intro hor
      cases hor with
      | inl hda => exact Nat.lt_of_lt_of_le hda h
      | inr hdb => exact hdb
  · simp only [h, ite_false]
    have hba : b < a := Nat.lt_of_not_ge h
    constructor
    · intro hda
      exact Or.inl hda
    · intro hor
      cases hor with
      | inl hda => exact hda
      | inr hdb => exact Nat.lt_trans hdb hba

/-! ## 2. Exact O(|V_DAG|) Loose De Bruijn BVar Range (ADV-V13-04) -/

inductive ExprModel where
  | bvar (idx : Nat)
  | const (cid : Nat)
  | sort (lvl : Nat)
  | app (fn arg : ExprModel)
  | lam (varType body : ExprModel)
  | forallE (varType body : ExprModel)
  | letE (varType val body : ExprModel)
  | mdata (inner : ExprModel)
  | proj (structId fieldIdx : Nat) (inner : ExprModel)
  deriving Repr

/-- Top-down specification: does `e` contain a loose `BVar` at binder depth `d`? -/
def hasLooseBVar (d : Nat) : ExprModel -> Bool
  | .bvar idx => Nat.ble d idx
  | .const _ => false
  | .sort _ => false
  | .app fn arg => hasLooseBVar d fn || hasLooseBVar d arg
  | .lam vt body => hasLooseBVar d vt || hasLooseBVar (Nat.succ d) body
  | .forallE vt body => hasLooseBVar d vt || hasLooseBVar (Nat.succ d) body
  | .letE vt val body => hasLooseBVar d vt || hasLooseBVar d val || hasLooseBVar (Nat.succ d) body
  | .mdata inner => hasLooseBVar d inner
  | .proj _ _ inner => hasLooseBVar d inner

/-- Bottom-up O(|V_DAG|) summary computed by `walk_expr` in v1.3. -/
def looseBVarRange : ExprModel -> Nat
  | .bvar idx => Nat.succ idx
  | .const _ => 0
  | .sort _ => 0
  | .app fn arg => maxNat (looseBVarRange fn) (looseBVarRange arg)
  | .lam vt body => maxNat (looseBVarRange vt) (looseBVarRange body - 1)
  | .forallE vt body => maxNat (looseBVarRange vt) (looseBVarRange body - 1)
  | .letE vt val body =>
      maxNat (maxNat (looseBVarRange vt) (looseBVarRange val)) (looseBVarRange body - 1)
  | .mdata inner => looseBVarRange inner
  | .proj _ _ inner => looseBVarRange inner

private theorem lt_sub_one_iff (d r : Nat) :
    d < r - 1 ↔ Nat.succ d < r := by
  cases r with
  | zero =>
      constructor
      · intro h; cases h
      · intro h; cases h
  | succ k =>
      change d < k ↔ Nat.succ d < Nat.succ k
      exact ⟨Nat.succ_lt_succ, Nat.lt_of_succ_lt_succ⟩

/-- Theorem 1: Universal exactness of bottom-up O(|V_DAG|) `looseBVarRange` at
    every binder depth `d` and every expression `e`. -/
theorem hasLooseBVar_iff_lt_looseBVarRange (e : ExprModel) :
    ∀ d : Nat, hasLooseBVar d e = true ↔ d < looseBVarRange e := by
  induction e with
  | bvar idx =>
      intro d
      unfold hasLooseBVar looseBVarRange
      constructor
      · intro h
        have hle : d <= idx := Nat.le_of_ble_eq_true h
        exact Nat.lt_succ_of_le hle
      · intro hlt
        have hle : d <= idx := Nat.le_of_lt_succ hlt
        exact Nat.ble_eq_true_of_le hle
  | const _ =>
      intro d
      unfold hasLooseBVar looseBVarRange
      constructor
      · intro h; cases h
      · intro h; cases h
  | sort _ =>
      intro d
      unfold hasLooseBVar looseBVarRange
      constructor
      · intro h; cases h
      · intro h; cases h
  | app fn arg ihFn ihArg =>
      intro d
      unfold hasLooseBVar looseBVarRange
      rw [Bool.or_eq_true, ihFn d, ihArg d, maxNat_gt_iff]
  | lam vt body ihVt ihBody =>
      intro d
      unfold hasLooseBVar looseBVarRange
      rw [Bool.or_eq_true, ihVt d, ihBody (Nat.succ d), maxNat_gt_iff, lt_sub_one_iff]
  | forallE vt body ihVt ihBody =>
      intro d
      unfold hasLooseBVar looseBVarRange
      rw [Bool.or_eq_true, ihVt d, ihBody (Nat.succ d), maxNat_gt_iff, lt_sub_one_iff]
  | letE vt val body ihVt ihVal ihBody =>
      intro d
      unfold hasLooseBVar looseBVarRange
      rw [Bool.or_eq_true, Bool.or_eq_true, ihVt d, ihVal d, ihBody (Nat.succ d),
          maxNat_gt_iff, maxNat_gt_iff, lt_sub_one_iff]
  | mdata inner ih =>
      intro d
      unfold hasLooseBVar looseBVarRange
      exact ih d
  | proj _ _ inner ih =>
      intro d
      unfold hasLooseBVar looseBVarRange
      exact ih d

/-- Theorem 2: Closedness characterization at root (`d = 0`) plus concrete
    witnesses separating unbound `BVar 0` from bound `Lam (Const 0) (BVar 0)`. -/
theorem looseBVarRange_zero_iff_closed_and_witness :
    (∀ e : ExprModel, looseBVarRange e = 0 ↔ hasLooseBVar 0 e = false) ∧
    looseBVarRange (.bvar 0) = 1 ∧
    looseBVarRange (.lam (.const 0) (.bvar 0)) = 0 := by
  refine ⟨?_, rfl, rfl⟩
  intro e
  have h0 := hasLooseBVar_iff_lt_looseBVarRange e 0
  constructor
  · intro hzero
    cases hb : hasLooseBVar 0 e with
    | false => rfl
    | true =>
        have hlt := h0.mp hb
        rw [hzero] at hlt
        cases hlt
  · intro hfalse
    cases hr : looseBVarRange e with
    | zero => rfl
    | succ k =>
        have hlt : 0 < k + 1 := Nat.zero_lt_succ k
        rw [← hr] at hlt
        have ht := h0.mpr hlt
        rw [hfalse] at ht
        cases ht

/-! ## 3. Universe `LParam` Declaration & No-Duplicate Hygiene (ADV-V13-03) -/

inductive LevelModel where
  | lzero
  | lsucc (inner : LevelModel)
  | lmax (a b : LevelModel)
  | limax (a b : LevelModel)
  | lparam (pid : Nat)
  | lmvar (mid : Nat)
  deriving Repr

def levelContainsParam (target : Nat) : LevelModel -> Bool
  | .lzero => false
  | .lsucc inner => levelContainsParam target inner
  | .lmax a b => levelContainsParam target a || levelContainsParam target b
  | .limax a b => levelContainsParam target a || levelContainsParam target b
  | .lparam pid => pid == target
  | .lmvar _ => false

def levelParamsDeclared (declared : List Nat) : LevelModel -> Bool
  | .lzero => true
  | .lsucc inner => levelParamsDeclared declared inner
  | .lmax a b => levelParamsDeclared declared a && levelParamsDeclared declared b
  | .limax a b => levelParamsDeclared declared a && levelParamsDeclared declared b
  | .lparam pid => listContainsNat declared pid
  | .lmvar _ => false

/-- Theorem 3: Universal `LParam` hygiene soundness — if `levelParamsDeclared declared l = true`,
    then every `LParam p` occurring anywhere in `l` is present in `declared`. -/
theorem levelParamsDeclared_implies_all_params_in_scope (declared : List Nat) (l : LevelModel) :
    levelParamsDeclared declared l = true ->
    ∀ p : Nat, levelContainsParam p l = true -> listContainsNat declared p = true := by
  induction l with
  | lzero =>
      intro _ p h
      unfold levelContainsParam at h
      cases h
  | lsucc inner ih =>
      intro hdec p hcont
      exact ih hdec p hcont
  | lmax a b ihA ihB =>
      intro hdec p hcont
      unfold levelParamsDeclared at hdec
      rw [Bool.and_eq_true] at hdec
      unfold levelContainsParam at hcont
      rw [Bool.or_eq_true] at hcont
      cases hcont with
      | inl ha => exact ihA hdec.1 p ha
      | inr hb => exact ihB hdec.2 p hb
  | limax a b ihA ihB =>
      intro hdec p hcont
      unfold levelParamsDeclared at hdec
      rw [Bool.and_eq_true] at hdec
      unfold levelContainsParam at hcont
      rw [Bool.or_eq_true] at hcont
      cases hcont with
      | inl ha => exact ihA hdec.1 p ha
      | inr hb => exact ihB hdec.2 p hb
  | lparam pid =>
      intro hdec p hcont
      unfold levelParamsDeclared at hdec
      unfold levelContainsParam at hcont
      have heq : pid = p := eq_of_beq hcont
      subst heq
      exact hdec
  | lmvar _ =>
      intro hdec _ _
      unfold levelParamsDeclared at hdec
      cases hdec

def v13LevelParamCheck (declared : List Nat) (l : LevelModel) : Bool :=
  noDupNat declared && levelParamsDeclared declared l

/-- Theorem 4: `v13LevelParamCheck` strictly rejects duplicate `levelParams` (`p :: p :: rest`)
    and undeclared ghost `LParam` nodes (`declared = []`, `LParam 7`). -/
theorem v13_level_param_check_rejects_dup_and_ghost :
    (∀ p : Nat, ∀ rest : List Nat, ∀ l : LevelModel,
      v13LevelParamCheck (p :: p :: rest) l = false) ∧
    (∀ ghost : Nat, v13LevelParamCheck [] (.lparam ghost) = false) := by
  constructor
  · intro p rest l
    unfold v13LevelParamCheck noDupNat listContainsNat
    simp only [beq_self_eq_true, Bool.true_or, Bool.not_true, Bool.false_and]
  · intro ghost
    rfl

/-! ## 4. Recursor Rule-RHS Spec Cone Closure (ADV-V13-01) -/

def allDigestsMatch (ids : List Nat) (chalDig solDig : Nat -> Nat) : Bool :=
  match ids with
  | [] => true
  | i :: rest => (chalDig i == solDig i) && allDigestsMatch rest chalDig solDig

def v12SpecConeCheck (typeAndValRefs : List Nat) (chalDig solDig : Nat -> Nat) : Bool :=
  allDigestsMatch typeAndValRefs chalDig solDig

def v13SpecConeCheck (typeAndValRefs ruleRhsRefs : List Nat) (chalDig solDig : Nat -> Nat) : Bool :=
  allDigestsMatch typeAndValRefs chalDig solDig &&
  allDigestsMatch ruleRhsRefs chalDig solDig

private theorem allDigestsMatch_false_of_mem_ne
    (ids : List Nat) (chalDig solDig : Nat -> Nat) (h : Nat)
    (hmem : h ∈ ids) (hne : chalDig h ≠ solDig h) :
    allDigestsMatch ids chalDig solDig = false := by
  induction ids with
  | nil => cases hmem
  | cons x rest ih =>
      unfold allDigestsMatch
      cases hmem with
      | head =>
          cases heq : (chalDig h == solDig h) with
          | false => rfl
          | true => exact False.elim (hne (eq_of_beq heq))
      | tail _ htail =>
          rw [ih htail]
          exact Bool.and_false _

/-- Theorem 5: Universal `ADV-V13-01` closure — any helper `h` referenced inside a
    recursor rule RHS whose digest differs between challenge and solution forces
    `v13SpecConeCheck` to return `false`. -/
theorem v13_rec_rule_rhs_spec_cone_detects_tamper
    (typeAndValRefs ruleRhsRefs : List Nat)
    (chalDig solDig : Nat -> Nat)
    (h : Nat)
    (hmem : h ∈ ruleRhsRefs)
    (hne : chalDig h ≠ solDig h) :
    v13SpecConeCheck typeAndValRefs ruleRhsRefs chalDig solDig = false := by
  unfold v13SpecConeCheck
  rw [allDigestsMatch_false_of_mem_ne ruleRhsRefs chalDig solDig h hmem hne]
  exact Bool.and_false _

/-! ## 5. Inductive-Owner Ctor Closure & Cycle Exemption (ADV-V13-02) -/

def allDeclsClean (ids : List Nat) (isClean : Nat -> Bool) : Bool :=
  match ids with
  | [] => true
  | i :: rest => isClean i && allDeclsClean rest isClean

def v12ReachableCheck (directRefs : List Nat) (isClean : Nat -> Bool) : Bool :=
  allDeclsClean directRefs isClean

def v13ReachableCheck (directRefs ownedCtorAndRecRefs : List Nat) (isClean : Nat -> Bool) : Bool :=
  allDeclsClean directRefs isClean && allDeclsClean ownedCtorAndRecRefs isClean

private theorem allDeclsClean_false_of_mem_dirty
    (ids : List Nat) (isClean : Nat -> Bool) (c : Nat)
    (hmem : c ∈ ids) (hdirty : isClean c = false) :
    allDeclsClean ids isClean = false := by
  induction ids with
  | nil => cases hmem
  | cons x rest ih =>
      unfold allDeclsClean
      cases hmem with
      | head =>
          rw [hdirty]
          rfl
      | tail _ htail =>
          rw [ih htail]
          exact Bool.and_false _

/-- Theorem 6: Universal `ADV-V13-02` closure — any dirty constructor or recursor `c`
    owned by a reachable auxiliary inductive (`c ∈ ownedCtorAndRecRefs`) forces
    `v13ReachableCheck` to reject (`false`). -/
theorem v13_inductive_ctor_closure_detects_hidden_axiom
    (directRefs ownedCtorAndRecRefs : List Nat)
    (isClean : Nat -> Bool)
    (c : Nat)
    (hmem : c ∈ ownedCtorAndRecRefs)
    (hdirty : isClean c = false) :
    v13ReachableCheck directRefs ownedCtorAndRecRefs isClean = false := by
  unfold v13ReachableCheck
  rw [allDeclsClean_false_of_mem_dirty ownedCtorAndRecRefs isClean c hmem hdirty]
  exact Bool.and_false _

/-- Back-edge cycle classifier with intra-family inductive exemption. -/
def isTrueCycleBackEdge (ownerOf : Nat -> Option Nat) (u v : Nat) : Bool :=
  match ownerOf u, ownerOf v with
  | some ou, some ov => !(ou == ov)
  | _, _ => true

/-- Theorem 7: Intra-family edges (`I <-> I.mk` with same owner `some indId`) are
    exempt from false cycle alarms, while any back-edge involving a non-family
    declaration (`ownerOf u = none`) or a different inductive family is flagged as
    a true cycle (`true`). -/
theorem v13_intra_family_edge_not_cycle_external_is_cycle :
    (∀ ownerOf : Nat -> Option Nat, ∀ u v indId : Nat,
      ownerOf u = some indId -> ownerOf v = some indId ->
      isTrueCycleBackEdge ownerOf u v = false) ∧
    (∀ ownerOf : Nat -> Option Nat, ∀ u v : Nat,
      ownerOf u = none -> isTrueCycleBackEdge ownerOf u v = true) ∧
    (∀ ownerOf : Nat -> Option Nat, ∀ u v ou ov : Nat,
      ownerOf u = some ou -> ownerOf v = some ov -> ou ≠ ov ->
      isTrueCycleBackEdge ownerOf u v = true) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ownerOf u v indId hu hv
    unfold isTrueCycleBackEdge
    rw [hu, hv]
    simp only [beq_self_eq_true, Bool.not_true]
  · intro ownerOf u v hu
    unfold isTrueCycleBackEdge
    rw [hu]
  · intro ownerOf u v ou ov hu hv hne
    unfold isTrueCycleBackEdge
    rw [hu, hv]
    cases heq : (ou == ov) with
    | false => simp only [heq, Bool.not_false]
    | true => exact False.elim (hne (eq_of_beq heq))

/-! ## 6. Strict NDJSON No-Shadowing & Known-Tag Parsing (ADV-V13-05) -/

def parseStreamNoShadowAux (seen : List Nat) : List (Nat × Nat) -> Option (List (Nat × Nat))
  | [] => some []
  | (did, dig) :: rest =>
      if listContainsNat seen did then
        none
      else
        match parseStreamNoShadowAux (did :: seen) rest with
        | none => none
        | some acc => some ((did, dig) :: acc)

def parseStreamNoShadow (stream : List (Nat × Nat)) : Option (List (Nat × Nat)) :=
  parseStreamNoShadowAux [] stream

private theorem parseStreamNoShadowAux_none_of_seen
    (seen : List Nat) (stream : List (Nat × Nat)) (did dig : Nat)
    (hseen : listContainsNat seen did = true)
    (hmem : (did, dig) ∈ stream) :
    parseStreamNoShadowAux seen stream = none := by
  induction stream generalizing seen with
  | nil => cases hmem
  | cons hd tl ih =>
      cases hd with
      | mk d1 g1 =>
          unfold parseStreamNoShadowAux
          cases hmem with
          | head =>
              rw [hseen]
              rfl
          | tail _ htl =>
              cases hc : listContainsNat seen d1 with
              | true => rfl
              | false =>
                  have hseen2 : listContainsNat (d1 :: seen) did = true := by
                    unfold listContainsNat
                    rw [hseen]
                    exact Bool.or_true _
                  have hrec := ih (d1 :: seen) hseen2 htl
                  simp only [hrec, Bool.false_eq_true, ite_false]

/-- Theorem 8: Universal `ADV-V13-05` no-shadowing theorem — if any declaration ID `did`
    appears first at the head of a suffix and again later in the stream,
    `parseStreamNoShadow` strictly rejects (`none`). -/
theorem ndjson_no_shadowing_rejects_duplicate_decl
    (seen : List Nat) (did dig1 dig2 : Nat) (rest : List (Nat × Nat))
    (hmem : (did, dig2) ∈ rest) :
    parseStreamNoShadowAux seen ((did, dig1) :: rest) = none := by
  unfold parseStreamNoShadowAux
  cases hc : listContainsNat seen did with
  | true => rfl
  | false =>
      have hseen : listContainsNat (did :: seen) did = true := by
        unfold listContainsNat
        simp only [beq_self_eq_true, Bool.true_or]
      have hrec := parseStreamNoShadowAux_none_of_seen (did :: seen) rest did dig2 hseen hmem
      simp only [hrec, Bool.false_eq_true, ite_false]

/-- Valid `lean4export` v3.1.0 top-level record tag IDs (0..9 = meta,in,il,ie,axiom,thm,def,opaque,quot,inductive). -/
def isKnownNdjsonTag (tagId : Nat) : Bool :=
  Nat.ble tagId 9

/-- Theorem 9: Any unknown NDJSON top-level record tag (`tagId >= 10`) is rejected. -/
theorem ndjson_rejects_unknown_record_tag (tagId : Nat) (h : 10 <= tagId) :
    isKnownNdjsonTag tagId = false := by
  unfold isKnownNdjsonTag
  cases hb : Nat.ble tagId 9 with
  | false => rfl
  | true =>
      have hle : tagId <= 9 := Nat.le_of_ble_eq_true hb
      have h10le9 : 10 <= 9 := Nat.le_trans h hle
      exact False.elim (Nat.not_succ_le_self 9 h10le9)

/-! ## 7. End-to-End Strict Dominance of v1.3 over v1.2 -/

structure V13CaseModel where
  typeAndValRefs : List Nat
  ruleRhsRefs : List Nat
  chalDig : Nat -> Nat
  solDig : Nat -> Nat
  directRefs : List Nat
  ownedCtorRefs : List Nat
  isClean : Nat -> Bool
  declaredLParams : List Nat
  usedLevel : LevelModel
  rootExpr : ExprModel
  ndjsonStream : List (Nat × Nat)
  ndjsonTopTag : Nat

def auditV12Model (c : V13CaseModel) : Bool :=
  v12SpecConeCheck c.typeAndValRefs c.chalDig c.solDig &&
  v12ReachableCheck c.directRefs c.isClean

def auditV13Model (c : V13CaseModel) : Bool :=
  v13SpecConeCheck c.typeAndValRefs c.ruleRhsRefs c.chalDig c.solDig &&
  v13ReachableCheck c.directRefs c.ownedCtorRefs c.isClean &&
  v13LevelParamCheck c.declaredLParams c.usedLevel &&
  (looseBVarRange c.rootExpr == 0) &&
  (parseStreamNoShadow c.ndjsonStream).isSome &&
  isKnownNdjsonTag c.ndjsonTopTag

def cleanV13Case : V13CaseModel :=
  { typeAndValRefs := [1, 2]
  , ruleRhsRefs := [10]
  , chalDig := fun i => i
  , solDig := fun i => i
  , directRefs := [1, 2]
  , ownedCtorRefs := [20]
  , isClean := fun _ => true
  , declaredLParams := [1]
  , usedLevel := .lparam 1
  , rootExpr := .lam (.const 1) (.bvar 0)
  , ndjsonStream := [(1, 100), (2, 200)]
  , ndjsonTopTag := 5 }

def witnessAdvV13_01 : V13CaseModel :=
  { cleanV13Case with solDig := fun i => if i == 10 then 999 else i }

def witnessAdvV13_02 : V13CaseModel :=
  { cleanV13Case with isClean := fun i => !(i == 20) }

def witnessAdvV13_03 : V13CaseModel :=
  { cleanV13Case with declaredLParams := [], usedLevel := .lparam 77 }

def witnessAdvV13_04 : V13CaseModel :=
  { cleanV13Case with rootExpr := .bvar 0 }

def witnessAdvV13_05 : V13CaseModel :=
  { cleanV13Case with ndjsonStream := [(1, 100), (1, 999)], ndjsonTopTag := 10 }

/-- Theorem 10: Universal soundness implication (`auditV13Model c = true -> auditV12Model c = true`)
    plus strict dominance over v1.2 on `cleanV13Case` and all five `ADV-V13-01..05` exploits. -/
theorem v13_strictly_dominates_v12 :
    (∀ c : V13CaseModel, auditV13Model c = true -> auditV12Model c = true) ∧
    auditV13Model cleanV13Case = true ∧
    (auditV12Model witnessAdvV13_01 = true ∧ auditV13Model witnessAdvV13_01 = false) ∧
    (auditV12Model witnessAdvV13_02 = true ∧ auditV13Model witnessAdvV13_02 = false) ∧
    (auditV12Model witnessAdvV13_03 = true ∧ auditV13Model witnessAdvV13_03 = false) ∧
    (auditV12Model witnessAdvV13_04 = true ∧ auditV13Model witnessAdvV13_04 = false) ∧
    (auditV12Model witnessAdvV13_05 = true ∧ auditV13Model witnessAdvV13_05 = false) := by
  refine ⟨?_, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  intro c h
  unfold auditV13Model v13SpecConeCheck v13ReachableCheck at h
  unfold auditV12Model v12SpecConeCheck v12ReachableCheck
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.2.1⟩

end ProofGateExprDagMetaAuditorV13

#print axioms ProofGateExprDagMetaAuditorV13.hasLooseBVar_iff_lt_looseBVarRange
#print axioms ProofGateExprDagMetaAuditorV13.looseBVarRange_zero_iff_closed_and_witness
#print axioms ProofGateExprDagMetaAuditorV13.levelParamsDeclared_implies_all_params_in_scope
#print axioms ProofGateExprDagMetaAuditorV13.v13_level_param_check_rejects_dup_and_ghost
#print axioms ProofGateExprDagMetaAuditorV13.v13_rec_rule_rhs_spec_cone_detects_tamper
#print axioms ProofGateExprDagMetaAuditorV13.v13_inductive_ctor_closure_detects_hidden_axiom
#print axioms ProofGateExprDagMetaAuditorV13.v13_intra_family_edge_not_cycle_external_is_cycle
#print axioms ProofGateExprDagMetaAuditorV13.ndjson_no_shadowing_rejects_duplicate_decl
#print axioms ProofGateExprDagMetaAuditorV13.ndjson_rejects_unknown_record_tag
#print axioms ProofGateExprDagMetaAuditorV13.v13_strictly_dominates_v12
