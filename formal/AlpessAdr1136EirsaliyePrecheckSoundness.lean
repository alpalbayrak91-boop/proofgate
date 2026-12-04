-- SPDX-License-Identifier: MIT
/-
  AlpessAdr1136EirsaliyePrecheckSoundness.lean
  Pure-Init Constructive Lean 4.36.0 Formal Verification for EYLEM-2409-12021350
  Topic: KONU-4-ONCU-ARGE-VITRIN x KONU-8-ALPESS-PLATFORM
  Target: alpess/adr_1136_eirsaliye_precheck.py & alpess/alpess_ubltr_reconcile.py
          UNECE ADR 1.1.3.6 1000-Point Rule (Kat1 x50, Kat2 x3, Kat3 x1, Kat4 x0)
          Pre-e-Irsaliye (DespatchAdvice) Deterministic Gate & Warning Suppression.
  Zero external imports, zero custom axioms, zero Classical.choice, zero propext.
  Currency Policy: Strictly USD integer cents / micro-units (zero chr(36)).
-/

set_option autoImplicit false
set_option warningAsError true

namespace AlpessAdr1136EirsaliyePrecheck

/-- UNECE ADR 1.1.3.6.3 Transport Categories 0..4. -/
inductive TransportCat where
  | cat0
  | cat1
  | cat2
  | cat3
  | cat4

/-- Physical carriage mode: ADR 1.1.3.6 applies solely to packaged loads. -/
inductive CarriageMode where
  | packaged
  | tank
  | bulk

/-- Single hazardous line item scaled to exact integer micro-units (mg or mL). -/
structure AdrCargoLine where
  cat : TransportCat
  microQty : Nat
  emptyUncleaned : Bool

/-- Carrier safety & ADR credential profile evaluated prior to cutting e-Irsaliye. -/
structure CarrierSafetyState where
  hasOrangePlate : Bool
  hasFullSrc5 : Bool
  hasT9Cert : Bool
  hasWritten543 : Bool
  hasFireExt2kg : Bool
  uetdsActive : Bool
  mixedLoadCompatible : Bool

/-- ADR 1.1.3.6.3 empty uncleaned packaging rule:
    Cat 1, 2, 3 empty uncleaned packagings map to Cat 4 (x0), whereas Cat 0 remains Cat 0. -/
def effectiveCat (c : TransportCat) (emptyUncleaned : Bool) : TransportCat :=
  match c, emptyUncleaned with
  | .cat0, _ => .cat0
  | .cat1, true => .cat4
  | .cat2, true => .cat4
  | .cat3, true => .cat4
  | .cat4, _ => .cat4
  | .cat1, false => .cat1
  | .cat2, false => .cat2
  | .cat3, false => .cat3

/-- Statutory multipliers: Kat1 x50, Kat2 x3, Kat3 x1, Kat4 x0 (Kat0 handled by disqualifier). -/
def catMultiplier : TransportCat -> Nat
  | .cat0 => 0
  | .cat1 => 50
  | .cat2 => 3
  | .cat3 => 1
  | .cat4 => 0

def lineMicroPoints (ln : AdrCargoLine) : Nat :=
  catMultiplier (effectiveCat ln.cat ln.emptyUncleaned) * ln.microQty

def lineIsActive (ln : AdrCargoLine) : Bool :=
  !(Nat.beq ln.microQty 0) || ln.emptyUncleaned

def lineIsCat0Active (ln : AdrCargoLine) : Bool :=
  match effectiveCat ln.cat ln.emptyUncleaned with
  | .cat0 => lineIsActive ln
  | _ => false

def manifestMicroPoints : List AdrCargoLine -> Nat
  | [] => 0
  | x :: xs => lineMicroPoints x + manifestMicroPoints xs

def manifestHasCat0 : List AdrCargoLine -> Bool
  | [] => false
  | x :: xs => lineIsCat0Active x || manifestHasCat0 xs

def manifestHasHazmat : List AdrCargoLine -> Bool
  | [] => false
  | x :: xs => lineIsActive x || manifestHasHazmat xs

/-- 1000 ADR points scaled by 1,000,000 micro-units per kg/L. -/
def microPointLimit : Nat := 1000000000

def modeAllows1136 : CarriageMode -> Bool
  | .packaged => true
  | .tank => false
  | .bulk => false

def exempt1136 (mode : CarriageMode) (xs : List AdrCargoLine) : Bool :=
  manifestHasHazmat xs && modeAllows1136 mode && !(manifestHasCat0 xs) &&
    Nat.ble (manifestMicroPoints xs) microPointLimit

def requiresFullAdr (mode : CarriageMode) (xs : List AdrCargoLine) : Bool :=
  manifestHasHazmat xs && !(exempt1136 mode xs)

def requiresOrangePlate (mode : CarriageMode) (xs : List AdrCargoLine) : Bool :=
  requiresFullAdr mode xs

def requiresFullSrc5 (mode : CarriageMode) (xs : List AdrCargoLine) : Bool :=
  requiresFullAdr mode xs

def baseHazmatSafetyOk (c : CarrierSafetyState) : Bool :=
  c.hasFireExt2kg && c.uetdsActive && c.mixedLoadCompatible

def fullAdrCredsOk (c : CarrierSafetyState) : Bool :=
  c.hasOrangePlate && c.hasFullSrc5 && c.hasT9Cert && c.hasWritten543

def canIssueEirsaliye (mode : CarriageMode) (xs : List AdrCargoLine) (c : CarrierSafetyState) : Bool :=
  match manifestHasHazmat xs with
  | false => true
  | true => baseHazmatSafetyOk c && (exempt1136 mode xs || fullAdrCredsOk c)

/-- Theorem 1: Empty-uncleaned category projection is idempotent across all categories and flags. -/
theorem effectiveCat_idempotent (c : TransportCat) (e : Bool) :
    effectiveCat (effectiveCat c e) e = effectiveCat c e := by
  cases c <;> cases e <;> rfl

/-- Theorem 2: Transport Category 0 never downgrades under empty-uncleaned packaging. -/
theorem effectiveCat_cat0_invariant (e : Bool) :
    effectiveCat .cat0 e = .cat0 := by
  cases e <;> rfl

/-- Theorem 3: Category 4 contributes exactly 0 points for every arbitrary quantity `q`. -/
theorem lineMicroPoints_cat4_zero (q : Nat) (e : Bool) :
    lineMicroPoints { cat := .cat4, microQty := q, emptyUncleaned := e } = 0 := by
  unfold lineMicroPoints effectiveCat catMultiplier
  cases e <;> exact Nat.zero_mul q

/-- Theorem 4: Empty uncleaned packaging of any category (including Cat 1..3 -> Cat 4) contributes 0 points. -/
theorem lineMicroPoints_emptyUncleaned_zero (c : TransportCat) (q : Nat) :
    lineMicroPoints { cat := c, microQty := q, emptyUncleaned := true } = 0 := by
  unfold lineMicroPoints effectiveCat catMultiplier
  cases c <;> exact Nat.zero_mul q

/-- Theorem 5: Exact homomorphic additivity of ADR 1.1.3.6 micro-points across manifest concatenation
    (proving LTL consolidation and sub-package splitting invariance). -/
theorem manifestMicroPoints_append (xs ys : List AdrCargoLine) :
    manifestMicroPoints (xs ++ ys) = manifestMicroPoints xs + manifestMicroPoints ys := by
  induction xs with
  | nil =>
      show manifestMicroPoints ys = 0 + manifestMicroPoints ys
      exact (Nat.zero_add (manifestMicroPoints ys)).symm
  | cons x rest ih =>
      show lineMicroPoints x + manifestMicroPoints (rest ++ ys) =
        (lineMicroPoints x + manifestMicroPoints rest) + manifestMicroPoints ys
      exact Eq.trans (congrArg (fun t => lineMicroPoints x + t) ih)
        (Eq.symm (Nat.add_assoc (lineMicroPoints x) (manifestMicroPoints rest) (manifestMicroPoints ys)))

private theorem bool_or_assoc_local (a b c : Bool) : (a || (b || c)) = ((a || b) || c) := by
  cases a <;> rfl

/-- Theorem 6: Boolean homomorphism for Category 0 presence across manifest concatenation. -/
theorem manifestHasCat0_append (xs ys : List AdrCargoLine) :
    manifestHasCat0 (xs ++ ys) = (manifestHasCat0 xs || manifestHasCat0 ys) := by
  induction xs with
  | nil =>
      show manifestHasCat0 ys = (false || manifestHasCat0 ys)
      rfl
  | cons x rest ih =>
      show (lineIsCat0Active x || manifestHasCat0 (rest ++ ys)) =
        ((lineIsCat0Active x || manifestHasCat0 rest) || manifestHasCat0 ys)
      exact Eq.trans
        (congrArg (fun t => lineIsCat0Active x || t) ih)
        (bool_or_assoc_local (lineIsCat0Active x) (manifestHasCat0 rest) (manifestHasCat0 ys))

/-- Theorem 7: Appending any Category 4 cargo line leaves total ADR 1.1.3.6 micro-points unchanged. -/
theorem cat4_append_preserves_points (xs : List AdrCargoLine) (q : Nat) (e : Bool) :
    manifestMicroPoints (xs ++ [{ cat := .cat4, microQty := q, emptyUncleaned := e }]) =
      manifestMicroPoints xs := by
  have hSingle : manifestMicroPoints [{ cat := .cat4, microQty := q, emptyUncleaned := e }] = 0 := by
    show lineMicroPoints { cat := .cat4, microQty := q, emptyUncleaned := e } + 0 = 0
    exact Eq.trans
      (congrArg (fun t => t + 0) (lineMicroPoints_cat4_zero q e))
      rfl
  exact Eq.trans
    (manifestMicroPoints_append xs [{ cat := .cat4, microQty := q, emptyUncleaned := e }])
    (Eq.trans (congrArg (fun t => manifestMicroPoints xs + t) hSingle) (Nat.add_zero (manifestMicroPoints xs)))

/-- Theorem 8: Appending cargo lines is monotonically non-decreasing in ADR 1.1.3.6 micro-points. -/
theorem monotone_append_points (xs ys : List AdrCargoLine) :
    manifestMicroPoints xs <= manifestMicroPoints (xs ++ ys) := by
  have hEq : manifestMicroPoints (xs ++ ys) = manifestMicroPoints xs + manifestMicroPoints ys :=
    manifestMicroPoints_append xs ys
  exact Eq.subst (motive := fun t => manifestMicroPoints xs <= t) (Eq.symm hEq)
    (Nat.le_add_right (manifestMicroPoints xs) (manifestMicroPoints ys))

/-- Theorem 9: Presence of any active Category 0 item strictly forbids ADR 1.1.3.6 exemption. -/
theorem cat0_strictly_forbids_exemption
    (mode : CarriageMode) (xs : List AdrCargoLine) (hCat0 : manifestHasCat0 xs = true) :
    exempt1136 mode xs = false := by
  unfold exempt1136
  cases manifestHasHazmat xs with
  | false => rfl
  | true =>
      cases modeAllows1136 mode with
      | false => rfl
      | true =>
          show (!(manifestHasCat0 xs) && Nat.ble (manifestMicroPoints xs) microPointLimit) = false
          exact congrArg (fun b => !b && Nat.ble (manifestMicroPoints xs) microPointLimit) hCat0

/-- Theorem 10: Tank and bulk carriage modes strictly forbid ADR 1.1.3.6 partial-load exemption. -/
theorem tank_and_bulk_forbid_exemption (xs : List AdrCargoLine) :
    exempt1136 .tank xs = false ∧ exempt1136 .bulk xs = false := by
  refine ⟨?_, ?_⟩
  · unfold exempt1136 modeAllows1136
    cases manifestHasHazmat xs <;> rfl
  · unfold exempt1136 modeAllows1136
    cases manifestHasHazmat xs <;> rfl

private theorem and_false_right_local (b : Bool) : (b && false) = false := by
  cases b <;> rfl

/-- Theorem 11: Every ADR 1.1.3.6 exempt partial load suppresses both orange-plate and full SRC-5 requirements. -/
theorem exempt1136_suppresses_orange_and_src5
    (mode : CarriageMode) (xs : List AdrCargoLine) (hEx : exempt1136 mode xs = true) :
    requiresOrangePlate mode xs = false ∧ requiresFullSrc5 mode xs = false := by
  have hReqFalse : requiresFullAdr mode xs = false := by
    unfold requiresFullAdr
    exact Eq.trans
      (congrArg (fun b => manifestHasHazmat xs && !b) hEx)
      (and_false_right_local (manifestHasHazmat xs))
  exact ⟨hReqFalse, hReqFalse⟩

/-- Theorem 12: Every qualifying <= 1000-point partial load permits e-Irsaliye issuance to a standard
    carrier without orange plates or full SRC-5, provided basic non-waivable safety holds. -/
theorem exempt1136_allows_standard_carrier_eirsaliye
    (xs : List AdrCargoLine) (c : CarrierSafetyState)
    (hEx : exempt1136 .packaged xs = true)
    (hBase : baseHazmatSafetyOk c = true) :
    canIssueEirsaliye .packaged xs c = true := by
  unfold canIssueEirsaliye
  cases manifestHasHazmat xs with
  | false => rfl
  | true =>
      exact Eq.trans
        (congrArg (fun b => b && (exempt1136 .packaged xs || fullAdrCredsOk c)) hBase)
        (congrArg (fun b => true && (b || fullAdrCredsOk c)) hEx)

/-- Theorem 13: Exceeding 1000 points (> 1,000,000,000 micro-points) enforces full ADR orange-plate & SRC-5
    and deterministically blocks e-Irsaliye issuance when the carrier lacks orange plate or SRC-5. -/
theorem over_limit_blocks_unplated_or_nonsrc5_carrier
    (mode : CarriageMode) (xs : List AdrCargoLine) (c : CarrierSafetyState)
    (hHaz : manifestHasHazmat xs = true)
    (hOver : Nat.ble (manifestMicroPoints xs) microPointLimit = false)
    (hMissing : c.hasOrangePlate = false ∨ c.hasFullSrc5 = false) :
    requiresOrangePlate mode xs = true ∧
      requiresFullSrc5 mode xs = true ∧
      canIssueEirsaliye mode xs c = false := by
  have hNotEx : exempt1136 mode xs = false := by
    unfold exempt1136
    cases manifestHasHazmat xs with
    | false => rfl
    | true =>
        cases modeAllows1136 mode with
        | false => rfl
        | true =>
            cases manifestHasCat0 xs with
            | true => rfl
            | false => exact hOver
  have hCredsFalse : fullAdrCredsOk c = false := by
    unfold fullAdrCredsOk
    cases hMissing with
    | inl hNoPlate =>
        exact congrArg (fun b => b && c.hasFullSrc5 && c.hasT9Cert && c.hasWritten543) hNoPlate
    | inr hNoSrc5 =>
        cases c.hasOrangePlate with
        | false => rfl
        | true => exact congrArg (fun b => true && b && c.hasT9Cert && c.hasWritten543) hNoSrc5
  have hFullTrue : requiresFullAdr mode xs = true := by
    unfold requiresFullAdr
    exact Eq.trans
      (congrArg (fun b => b && !(exempt1136 mode xs)) hHaz)
      (congrArg (fun b => true && !b) hNotEx)
  have hBlock : canIssueEirsaliye mode xs c = false := by
    unfold canIssueEirsaliye
    have hInner : (exempt1136 mode xs || fullAdrCredsOk c) = false :=
      Eq.trans (congrArg (fun b => b || fullAdrCredsOk c) hNotEx) hCredsFalse
    have hBody : (baseHazmatSafetyOk c && (exempt1136 mode xs || fullAdrCredsOk c)) = false :=
      Eq.trans (congrArg (fun b => baseHazmatSafetyOk c && b) hInner) (and_false_right_local (baseHazmatSafetyOk c))
    exact Eq.trans
      (congrArg (fun b => match b with | false => true | true => baseHazmatSafetyOk c && (exempt1136 mode xs || fullAdrCredsOk c)) hHaz)
      hBody
  exact ⟨hFullTrue, hFullTrue, hBlock⟩

#print axioms effectiveCat_idempotent
#print axioms effectiveCat_cat0_invariant
#print axioms lineMicroPoints_cat4_zero
#print axioms lineMicroPoints_emptyUncleaned_zero
#print axioms manifestMicroPoints_append
#print axioms manifestHasCat0_append
#print axioms cat4_append_preserves_points
#print axioms monotone_append_points
#print axioms cat0_strictly_forbids_exemption
#print axioms tank_and_bulk_forbid_exemption
#print axioms exempt1136_suppresses_orange_and_src5
#print axioms exempt1136_allows_standard_carrier_eirsaliye
#print axioms over_limit_blocks_unplated_or_nonsrc5_carrier

end AlpessAdr1136EirsaliyePrecheck
