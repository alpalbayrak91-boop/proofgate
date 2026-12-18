-- SPDX-License-Identifier: MIT
/-
  ProofGate Formal Verification Module:
  NLnet PostgreSQL 17 TIMESTAMPTZ 11:00Z Constraint, CET/CEST Civil-Time Phase Shift,
  Migration Idempotency, and FLOSS funding.json v1.1.0 Referential Closure Soundness.

  Zero external axioms, zero sorry, zero chr(36), Pure-Init Lean 4.
-/

set_option autoImplicit false
set_option warningAsError true

namespace ProofGate.NlnetCivilTimeAndFundingSoundness

def usPerSecond : Int := 1000000
def usPerMinute : Int := 60000000
def usPerHour : Int := 3600000000
def usPerDay : Int := 86400000000

def utc1000zUs : Int := 36000000000
def utc1100zUs : Int := 39600000000
def utc1200zUs : Int := 43200000000

def cetOffsetUs : Int := 3600000000
def cestOffsetUs : Int := 7200000000

/-- PostgreSQL TIMESTAMPTZ input parser maps (localCivilUs, inputOffsetUs) -> UTC epoch microseconds. -/
def parseTimestamptzToUtc (localCivilUs inputOffsetUs : Int) : Int :=
  localCivilUs - inputOffsetUs

def dayModUs (utcUs : Int) : Int :=
  utcUs % usPerDay

def pgExtractHourUtc (utcUs : Int) : Int :=
  (dayModUs utcUs) / usPerHour

def pgExtractMinuteUtc (utcUs : Int) : Int :=
  ((dayModUs utcUs) % usPerHour) / usPerMinute

/-- PG17 EXTRACT(SECOND FROM ts) preserves all 6 microsecond digits: zero iff minute-remainder is 0. -/
def pgExtractSecondMicrosUtc (utcUs : Int) : Int :=
  (dayModUs utcUs) % usPerMinute

def isUtc1100z (utcUs : Int) : Prop :=
  pgExtractHourUtc utcUs = 11 ∧
  pgExtractMinuteUtc utcUs = 0 ∧
  pgExtractSecondMicrosUtc utcUs = 0

def isUtc1000z (utcUs : Int) : Prop :=
  pgExtractHourUtc utcUs = 10 ∧
  pgExtractMinuteUtc utcUs = 0 ∧
  pgExtractSecondMicrosUtc utcUs = 0

def chkFirsatNlnet1100z (isNlnetProvider : Bool) (utcUs : Int) : Prop :=
  isNlnetProvider = false ∨ isUtc1100z utcUs

def isLocalNoon (utcUs tzOffsetUs : Int) : Prop :=
  let localMod := (utcUs + tzOffsetUs) % usPerDay
  localMod / usPerHour = 12 ∧
  (localMod % usPerHour) / usPerMinute = 0 ∧
  localMod % usPerMinute = 0

def isAmsterdamNoon (utcUs : Int) (isSummerCest : Bool) : Prop :=
  if isSummerCest then isLocalNoon utcUs cestOffsetUs else isLocalNoon utcUs cetOffsetUs

/-- Theorem 1: Input timezone offset invariance of PostgreSQL TIMESTAMPTZ canonicalization. -/
theorem timestamptz_offset_canonical_invariance (utcUs offsetUs : Int) :
    parseTimestamptzToUtc (utcUs + offsetUs) offsetUs = utcUs := by
  unfold parseTimestamptzToUtc
  omega

/-- Theorem 2: Exact modular characterization of PG17 EXTRACT(HOUR/MINUTE/SECOND AT TIME ZONE 'UTC') = 11:00:00.000000. -/
theorem pg_extract_1100z_iff_day_mod (utcUs : Int) :
    isUtc1100z utcUs ↔ dayModUs utcUs = utc1100zUs := by
  unfold isUtc1100z pgExtractHourUtc pgExtractMinuteUtc pgExtractSecondMicrosUtc
  unfold dayModUs usPerDay usPerHour usPerMinute utc1100zUs
  omega

/-- Theorem 3: Exact modular characterization of 10:00:00.000000 UTC (summer 12:00 CEST target). -/
theorem pg_extract_1000z_iff_day_mod (utcUs : Int) :
    isUtc1000z utcUs ↔ dayModUs utcUs = utc1000zUs := by
  unfold isUtc1000z pgExtractHourUtc pgExtractMinuteUtc pgExtractSecondMicrosUtc
  unfold dayModUs usPerDay usPerHour usPerMinute utc1000zUs
  omega

/-- Theorem 4: Universal positive sub-day perturbation rejection (from +1 microsecond up to +12h59m59.999999s). -/
theorem positive_microsecond_drift_rejected (dayIdx deltaUs : Int)
    (hPos : 0 < deltaUs) (hBound : deltaUs < usPerDay - utc1100zUs) :
    ¬ isUtc1100z (dayIdx * usPerDay + utc1100zUs + deltaUs) := by
  rw [pg_extract_1100z_iff_day_mod]
  unfold dayModUs usPerDay utc1100zUs at *
  omega

/-- Theorem 5: Universal negative sub-day perturbation rejection (from -1 microsecond down to -11h00m00.000000s). -/
theorem negative_microsecond_drift_rejected (dayIdx deltaUs : Int)
    (hPos : 0 < deltaUs) (hBound : deltaUs ≤ utc1100zUs) :
    ¬ isUtc1100z (dayIdx * usPerDay + utc1100zUs - deltaUs) := by
  rw [pg_extract_1100z_iff_day_mod]
  unfold dayModUs usPerDay utc1100zUs at *
  omega

/-- Theorem 6: Non-NLnet provider rows unconditionally satisfy chk_firsat_katalogu_nlnet_1100z_utc. -/
theorem non_nlnet_provider_unconditional_accept (utcUs : Int) :
    chkFirsatNlnet1100z false utcUs := by
  unfold chkFirsatNlnet1100z
  exact Or.inl rfl

/-- Theorem 7: Winter CET (+01:00) 12:00 noon is strictly equivalent to 11:00:00.000000 UTC. -/
theorem winter_cet_noon_iff_utc_1100z (utcUs : Int) :
    isLocalNoon utcUs cetOffsetUs ↔ isUtc1100z utcUs := by
  rw [pg_extract_1100z_iff_day_mod]
  unfold isLocalNoon dayModUs cetOffsetUs usPerDay usPerHour usPerMinute utc1100zUs
  omega

/-- Theorem 8: Summer CEST (+02:00) 12:00 noon is strictly equivalent to 10:00:00.000000 UTC. -/
theorem summer_cest_noon_iff_utc_1000z (utcUs : Int) :
    isLocalNoon utcUs cestOffsetUs ↔ isUtc1000z utcUs := by
  rw [pg_extract_1000z_iff_day_mod]
  unfold isLocalNoon dayModUs cestOffsetUs usPerDay usPerHour usPerMinute utc1000zUs
  omega

/-- Theorem 9 (DST Impossibility / Phase-Shift Counterexample):
    Every true summer NLnet 12:00 CEST deadline (Apr/Jun/Aug/Oct) is rejected by static 11:00Z CHECK,
    with an exact +3,600,000,000 microsecond (+1 hour) phase discrepancy. -/
theorem summer_cest_noon_rejected_by_static_1100z (utcUs : Int)
    (hSummerNoon : isLocalNoon utcUs cestOffsetUs) :
    ¬ isUtc1100z utcUs ∧ dayModUs utcUs + usPerHour = utc1100zUs := by
  have h10 : isUtc1000z utcUs := (summer_cest_noon_iff_utc_1000z utcUs).mp hSummerNoon
  rw [pg_extract_1000z_iff_day_mod] at h10
  rw [pg_extract_1100z_iff_day_mod]
  unfold dayModUs utc1000zUs utc1100zUs usPerHour at *
  omega

/-- Theorem 10: IANA Europe/Amsterdam 12:00 rule unifies winter 11:00Z and summer 10:00Z deadlines. -/
theorem amsterdam_noon_unifies_winter_and_summer (utcUs : Int) (isSummerCest : Bool) :
    isAmsterdamNoon utcUs isSummerCest ↔
      (if isSummerCest then isUtc1000z utcUs else isUtc1100z utcUs) := by
  cases isSummerCest with
  | false =>
    unfold isAmsterdamNoon
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact winter_cet_noon_iff_utc_1100z utcUs
  | true =>
    unfold isAmsterdamNoon
    simp only [↓reduceIte]
    exact summer_cest_noon_iff_utc_1000z utcUs

/-- Migration row model for v15_250 IS DISTINCT FROM remediation idempotency. -/
structure CatalogRow where
  firsatId : Nat
  isNlnet : Bool
  deadlineUs : Int
  deriving DecidableEq, Repr

def isTargetNlnetRow (r : CatalogRow) : Bool :=
  r.isNlnet && (r.firsatId == 1 || r.firsatId == 6 || r.firsatId == 7)

def remediateRow (canonicalUs : Int) (r : CatalogRow) : CatalogRow :=
  if isTargetNlnetRow r && decide (r.deadlineUs ≠ canonicalUs) then
    { r with deadlineUs := canonicalUs }
  else
    r

def needsRemediationUpdate (canonicalUs : Int) (r : CatalogRow) : Bool :=
  isTargetNlnetRow r && decide (r.deadlineUs ≠ canonicalUs)

/-- Theorem 11: v15_250 UPDATE remediation is strictly idempotent and reaches 0-row fixed point on re-apply. -/
theorem v15_250_remediation_idempotent_and_zero_reapply (canonicalUs : Int) (r : CatalogRow) :
    remediateRow canonicalUs (remediateRow canonicalUs r) = remediateRow canonicalUs r ∧
    needsRemediationUpdate canonicalUs (remediateRow canonicalUs r) = false := by
  unfold remediateRow needsRemediationUpdate isTargetNlnetRow
  by_cases hTarget : (r.isNlnet && (r.firsatId == 1 || r.firsatId == 6 || r.firsatId == 7)) = true
  · by_cases hDiff : r.deadlineUs ≠ canonicalUs
    · simp [hTarget, hDiff]
    · have hEq : r.deadlineUs = canonicalUs := Classical.not_not.mp hDiff
      simp [hTarget, hEq]
  · simp [hTarget]

/-- FLOSS funding.json v1.1.0 plan-to-channel referential closure model. -/
structure FundingPlan where
  guid : String
  channels : List String
  deriving DecidableEq, Repr

def planChannelsClosed (validChannelGuids : List String) (p : FundingPlan) : Bool :=
  (p.channels.isEmpty == false) && p.channels.all (fun ch => validChannelGuids.contains ch)

def allPlansReferentiallyClosed (validChannelGuids : List String) (plans : List FundingPlan) : Bool :=
  (plans.isEmpty == false) && plans.all (planChannelsClosed validChannelGuids)

/-- Theorem 12: Soundness of boolean funding.json v1.1.0 plan-channel foreign-key validator. -/
theorem funding_v110_referential_closure_sound
    (validChannelGuids : List String) (plans : List FundingPlan)
    (hOk : allPlansReferentiallyClosed validChannelGuids plans = true) :
    ∀ p, p ∈ plans → p.channels ≠ [] ∧ ∀ ch, ch ∈ p.channels → ch ∈ validChannelGuids := by
  unfold allPlansReferentiallyClosed at hOk
  rw [Bool.and_eq_true, List.all_eq_true] at hOk
  intro p hp
  have hpOk : planChannelsClosed validChannelGuids p = true := hOk.2 p hp
  unfold planChannelsClosed at hpOk
  rw [Bool.and_eq_true, List.all_eq_true] at hpOk
  constructor
  · intro hEmpty
    rw [hEmpty] at hpOk
    simp at hpOk
  · intro ch hch
    have hContains : validChannelGuids.contains ch = true := hpOk.2 ch hch
    exact List.contains_iff_mem.mp hContains

#print axioms timestamptz_offset_canonical_invariance
#print axioms pg_extract_1100z_iff_day_mod
#print axioms pg_extract_1000z_iff_day_mod
#print axioms positive_microsecond_drift_rejected
#print axioms negative_microsecond_drift_rejected
#print axioms non_nlnet_provider_unconditional_accept
#print axioms winter_cet_noon_iff_utc_1100z
#print axioms summer_cest_noon_iff_utc_1000z
#print axioms summer_cest_noon_rejected_by_static_1100z
#print axioms amsterdam_noon_unifies_winter_and_summer
#print axioms v15_250_remediation_idempotent_and_zero_reapply
#print axioms funding_v110_referential_closure_sound

end ProofGate.NlnetCivilTimeAndFundingSoundness
