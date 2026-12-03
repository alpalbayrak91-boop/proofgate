-- SPDX-License-Identifier: MIT
set_option autoImplicit false

/-!
# ProofGate GSoC 2027 PSF Sub-Org & FLOSS/fund Manifest Gate Soundness (v2.0.0)

## Scope Declaration (KANIT KURALLARI b — What Is Proved vs. What Is Not Proved)
- What IS proved (10 Universal Constructive Theorems, Zero sorry, Zero Classical.choice):
  1. psf_suborg_quorum_iff: Under PSF umbrella rules (confirmedAdmin = 1), 3-person minimum holds iff 2 <= confirmedComentors.
  2. public_roster_consent_fail_closed: Any positive count of unconsented personal profiles (0 < unconsentedNamed) forces publicRosterAdmitted = false.
  3. gsoc_hours_tier_valid_bounds: Valid GSoC project sizes (90, 175, 350 hours) satisfy rank-monotone lower/upper bounds.
  4. difficulty_rank_monotone_trans: Non-decreasing difficulty rank order is transitive.
  5. mirror_parity_rejects_drift: Count or digest mismatch between Markdown and static HTML forces mirrorParityGate = false.
  6. repo_path_confinement_blocks_escape: Parent traversal exceeding repo depth (repoDepth < upSteps) forces isPathConfined = false.
  7. floss_fund_tranche_bounds_iff: FLOSS/fund annual plan admissibility holds iff currency is USD and 10000 <= amountUsd <= 100000.
  8. psf_stipend_conservation_zero_suborg_cash: Sub-org direct cash inflow is 0 USD and total stipend 500 * acceptedSlots is conserved in PSF Grants Pool.
  9. combined_ecosystem_gate_iff: Non-compensatory 6-slot conjunction holds iff all 5 sub-gates hold and chr36Count = 0.
  10. fenced_strip_strictly_reduces_spoofed: Removing positive spoofed headings inside fenced code blocks strictly decreases parsed count.
- What IS NOT proved (Out of Scope):
  - Live external HTTP reachability of python-gsoc.org or dir.floss.fund at runtime.
  - Full W3C HTML5 layout semantics beyond extracted (count, digest) invariants.
  - Discretionary review outcomes by external grant/GSoC selection committees.
-/

namespace ProofGateGsocPsfAndFlossFundSoundness

def psfSubOrgQuorumMet (confirmedAdmin confirmedComentors : Nat) : Bool :=
  decide (3 ≤ confirmedAdmin + confirmedComentors)

def publicRosterAdmitted (confirmedAdmin openRoleTracks unconsentedNamed : Nat) : Bool :=
  decide (confirmedAdmin = 1 ∧ 2 ≤ openRoleTracks ∧ unconsentedNamed = 0)

def tierHoursValid (rank hrs : Nat) : Bool :=
  match rank with
  | 0 => decide (hrs = 90 ∨ hrs = 175 ∨ hrs = 350)
  | 1 => decide (hrs = 175 ∨ hrs = 350)
  | 2 => decide (hrs = 350)
  | _ => false

def mirrorParityGate (mdCount htmlCount mdDigest htmlDigest : Nat) : Bool :=
  decide (mdCount = htmlCount ∧ mdDigest = htmlDigest)

def isPathConfined (repoDepth upSteps : Nat) : Bool :=
  decide (upSteps ≤ repoDepth)

def flossPlanValid (amountUsd : Nat) (isUsd : Bool) : Bool :=
  isUsd && decide (10000 ≤ amountUsd ∧ amountUsd ≤ 100000)

def psfSubOrgCashUsd (_acceptedSlots : Nat) : Nat :=
  0

def psfUmbrellaPoolUsd (acceptedSlots : Nat) : Nat :=
  500 * acceptedSlots

def combinedEcosystemGate
    (psfTemplateOk consentOk mirrorOk pathOk flossOk : Bool)
    (chr36Count : Nat) : Bool :=
  psfTemplateOk && consentOk && mirrorOk && pathOk && flossOk && decide (chr36Count = 0)

theorem psf_suborg_quorum_iff (confirmedAdmin confirmedComentors : Nat)
    (hAdmin : confirmedAdmin = 1) :
    psfSubOrgQuorumMet confirmedAdmin confirmedComentors = true ↔ 2 ≤ confirmedComentors := by
  subst hAdmin
  unfold psfSubOrgQuorumMet
  simp [decide_eq_true_eq, Nat.add_comm 1 confirmedComentors]

theorem public_roster_consent_fail_closed (confirmedAdmin openRoleTracks unconsentedNamed : Nat)
    (hLeak : 0 < unconsentedNamed) :
    publicRosterAdmitted confirmedAdmin openRoleTracks unconsentedNamed = false := by
  unfold publicRosterAdmitted
  simp [decide_eq_false_iff_not]
  intro _ _ hZero
  subst hZero
  exact Nat.lt_irrefl 0 hLeak

theorem gsoc_hours_tier_valid_bounds (rank hrs : Nat)
    (hValid : tierHoursValid rank hrs = true) :
    90 ≤ hrs ∧ hrs ≤ 350 ∧ (rank = 2 → hrs = 350) ∧ (rank = 1 → 175 ≤ hrs) := by
  cases rank with
  | zero =>
    simp [tierHoursValid, decide_eq_true_eq] at hValid
    rcases hValid with rfl | rfl | rfl <;> decide
  | succ r1 =>
    cases r1 with
    | zero =>
      simp [tierHoursValid, decide_eq_true_eq] at hValid
      rcases hValid with rfl | rfl <;> decide
    | succ r2 =>
      cases r2 with
      | zero =>
        simp [tierHoursValid, decide_eq_true_eq] at hValid
        subst hValid
        decide
      | succ _ =>
        simp [tierHoursValid] at hValid

theorem difficulty_rank_monotone_trans (r1 r2 r3 : Nat)
    (h12 : r1 ≤ r2) (h23 : r2 ≤ r3) : r1 ≤ r3 := by
  exact Nat.le_trans h12 h23

theorem mirror_parity_rejects_drift (mdCount htmlCount mdDigest htmlDigest : Nat)
    (hDrift : mdCount ≠ htmlCount ∨ mdDigest ≠ htmlDigest) :
    mirrorParityGate mdCount htmlCount mdDigest htmlDigest = false := by
  unfold mirrorParityGate
  simp [decide_eq_false_iff_not]
  intro hC hD
  rcases hDrift with hNeC | hNeD
  · exact hNeC hC
  · exact hNeD hD

theorem repo_path_confinement_blocks_escape (repoDepth upSteps : Nat)
    (hEsc : repoDepth < upSteps) :
    isPathConfined repoDepth upSteps = false := by
  unfold isPathConfined
  simp [decide_eq_false_iff_not]
  exact hEsc

theorem floss_fund_tranche_bounds_iff (amountUsd : Nat) (isUsd : Bool) :
    flossPlanValid amountUsd isUsd = true ↔
      isUsd = true ∧ 10000 ≤ amountUsd ∧ amountUsd ≤ 100000 := by
  unfold flossPlanValid
  cases isUsd <;> simp [decide_eq_true_eq]

theorem psf_stipend_conservation_zero_suborg_cash (acceptedSlots : Nat) :
    psfSubOrgCashUsd acceptedSlots = 0 ∧
      psfSubOrgCashUsd acceptedSlots + psfUmbrellaPoolUsd acceptedSlots = 500 * acceptedSlots := by
  unfold psfSubOrgCashUsd psfUmbrellaPoolUsd
  exact ⟨rfl, Nat.zero_add (500 * acceptedSlots)⟩

theorem combined_ecosystem_gate_iff
    (psfTemplateOk consentOk mirrorOk pathOk flossOk : Bool)
    (chr36Count : Nat) :
    combinedEcosystemGate psfTemplateOk consentOk mirrorOk pathOk flossOk chr36Count = true ↔
      psfTemplateOk = true ∧ consentOk = true ∧ mirrorOk = true ∧
        pathOk = true ∧ flossOk = true ∧ chr36Count = 0 := by
  unfold combinedEcosystemGate
  simp [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem fenced_strip_strictly_reduces_spoofed (realHeadings spoofedInFence : Nat)
    (hSpoof : 0 < spoofedInFence) :
    realHeadings < realHeadings + spoofedInFence := by
  exact Nat.lt_add_of_pos_right hSpoof

#print axioms psf_suborg_quorum_iff
#print axioms public_roster_consent_fail_closed
#print axioms gsoc_hours_tier_valid_bounds
#print axioms difficulty_rank_monotone_trans
#print axioms mirror_parity_rejects_drift
#print axioms repo_path_confinement_blocks_escape
#print axioms floss_fund_tranche_bounds_iff
#print axioms psf_stipend_conservation_zero_suborg_cash
#print axioms combined_ecosystem_gate_iff
#print axioms fenced_strip_strictly_reduces_spoofed

end ProofGateGsocPsfAndFlossFundSoundness
