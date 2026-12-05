-- SPDX-License-Identifier: MIT
set_option autoImplicit false
set_option warningAsError true

/-!
# ProofGate SLSA v1.0 Handoff Debt & WACZ Citation-Drift Soundness

Pure Lean 4.36.0 Init formalization (0 external imports, zero unproved holes,
zero finite-evaluation tactics, constructive symbolic proofs only, KURAL-3 clean).

Package: EYLEM-31592-12020950
Topic: KONU-4-ONCU-ARGE-VITRIN

Formalizes:
1. Bounded Continuation Contract (`HandoffDebt`) 5-field validity predicate
   (`changedFilesCount > 0`, `evidenceLen > 0`, `uncertaintyLen > 0`,
   valid `RollbackRisk`, `methodLen > 0`) and EN/TR alias synchronization.
2. Cross-layer Handoff Debt parity across `datapackage.json`, SLSA `predicate`,
   and SLSA `buildDefinition.internalParameters`.
3. ACL 2026 citation-drift source-claim alignment predicate (`claimAligned`)
   enforcing archived external URL membership, required token inclusion,
   numeric anchor conservation, lexical overlap floor (`overlapBps >= minOverlapBps`),
   and zero sentence-polarity inversion.
4. End-to-end fail-closed soundness of `verifyWaczHandoff`: acceptance implies
   valid Handoff Debt, cross-layer parity, DSSE signature validity, resource
   digest conservation, non-empty claim set, and universal claim alignment.
-/

namespace AlpLab.ProofGate.HandoffDebtWacz

inductive RollbackRisk where
  | none
  | low
  | medium
  | high
  | critical
  deriving DecidableEq, Repr

inductive Verdict where
  | accept
  | reject
  deriving DecidableEq, Repr

structure HandoffDebt where
  changedFilesCount : Nat
  evidenceLen       : Nat
  uncertaintyLen    : Nat
  rollbackRisk      : Option RollbackRisk
  methodLen         : Nat
  aliasSynced       : Bool
  deriving DecidableEq, Repr

def validHandoffDebt (hd : HandoffDebt) : Bool :=
  (0 < hd.changedFilesCount) &&
  (0 < hd.evidenceLen) &&
  (0 < hd.uncertaintyLen) &&
  hd.rollbackRisk.isSome &&
  (0 < hd.methodLen) &&
  hd.aliasSynced

structure WaczClaimCheck where
  sourceUrlArchived     : Bool
  requiredTokensPresent : Bool
  numericAnchorsMatched : Bool
  overlapBps            : Nat
  polarityInverted      : Bool
  deriving DecidableEq, Repr

def claimAligned (c : WaczClaimCheck) (minOverlapBps : Nat) : Bool :=
  c.sourceUrlArchived &&
  c.requiredTokensPresent &&
  c.numericAnchorsMatched &&
  (minOverlapBps <= c.overlapBps) &&
  (!c.polarityInverted)

def allClaimsAligned : List WaczClaimCheck -> Nat -> Bool
  | [], _ => true
  | c :: cs, minBps => claimAligned c minBps && allClaimsAligned cs minBps

structure WaczEnvelopeState where
  datapackageDebt : HandoffDebt
  predicateDebt   : HandoffDebt
  internalDebt    : HandoffDebt
  dsseVerified    : Bool
  digestsVerified : Bool
  claims          : List WaczClaimCheck
  minOverlapBps   : Nat
  deriving DecidableEq, Repr

def crossLayerDebtSynced (st : WaczEnvelopeState) : Bool :=
  (st.datapackageDebt == st.predicateDebt) &&
  (st.predicateDebt == st.internalDebt)

def verifyWaczHandoff (st : WaczEnvelopeState) : Verdict :=
  if validHandoffDebt st.predicateDebt &&
     crossLayerDebtSynced st &&
     st.dsseVerified &&
     st.digestsVerified &&
     (0 < st.claims.length) &&
     allClaimsAligned st.claims st.minOverlapBps
  then Verdict.accept
  else Verdict.reject

theorem hd_t01_rejects_empty_changed_files (hd : HandoffDebt)
    (hEmpty : hd.changedFilesCount = 0) :
    validHandoffDebt hd = false := by
  unfold validHandoffDebt
  rw [hEmpty]
  simp

#print axioms hd_t01_rejects_empty_changed_files

theorem hd_t02_rejects_missing_rollback_risk (hd : HandoffDebt)
    (hNone : hd.rollbackRisk = none) :
    validHandoffDebt hd = false := by
  unfold validHandoffDebt
  rw [hNone]
  simp

#print axioms hd_t02_rejects_missing_rollback_risk

theorem hd_t03_rejects_alias_desync (hd : HandoffDebt)
    (hDesync : hd.aliasSynced = false) :
    validHandoffDebt hd = false := by
  unfold validHandoffDebt
  rw [hDesync]
  simp

#print axioms hd_t03_rejects_alias_desync

theorem hd_t04_valid_implies_all_five_fields (hd : HandoffDebt)
    (hValid : validHandoffDebt hd = true) :
    0 < hd.changedFilesCount ∧
    0 < hd.evidenceLen ∧
    0 < hd.uncertaintyLen ∧
    hd.rollbackRisk.isSome = true ∧
    0 < hd.methodLen ∧
    hd.aliasSynced = true := by
  unfold validHandoffDebt at hValid
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hValid
  rcases hValid with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  exact ⟨h1, h2, h3, h4, h5, h6⟩

#print axioms hd_t04_valid_implies_all_five_fields

theorem hd_t05_cross_layer_sync_transitive (st : WaczEnvelopeState)
    (hSync : crossLayerDebtSynced st = true) :
    st.datapackageDebt = st.predicateDebt ∧ st.datapackageDebt = st.internalDebt := by
  unfold crossLayerDebtSynced at hSync
  simp only [Bool.and_eq_true, beq_iff_eq] at hSync
  rcases hSync with ⟨h12, h23⟩
  exact ⟨h12, Eq.trans h12 h23⟩

#print axioms hd_t05_cross_layer_sync_transitive

theorem hd_t06_rejects_datapackage_predicate_desync (st : WaczEnvelopeState)
    (hNe : st.datapackageDebt ≠ st.predicateDebt) :
    verifyWaczHandoff st = Verdict.reject := by
  unfold verifyWaczHandoff crossLayerDebtSynced
  have hBeq : (st.datapackageDebt == st.predicateDebt) = false := beq_false_of_ne hNe
  rw [hBeq]
  simp

#print axioms hd_t06_rejects_datapackage_predicate_desync

theorem hd_t07_claim_rejects_numeric_anchor_drift (c : WaczClaimCheck) (minBps : Nat)
    (hDrift : c.numericAnchorsMatched = false) :
    claimAligned c minBps = false := by
  unfold claimAligned
  rw [hDrift]
  simp

#print axioms hd_t07_claim_rejects_numeric_anchor_drift

theorem hd_t08_claim_rejects_polarity_inversion (c : WaczClaimCheck) (minBps : Nat)
    (hPol : c.polarityInverted = true) :
    claimAligned c minBps = false := by
  unfold claimAligned
  rw [hPol]
  simp

#print axioms hd_t08_claim_rejects_polarity_inversion

theorem hd_t09_claim_rejects_low_overlap (c : WaczClaimCheck) (minBps : Nat)
    (hLow : c.overlapBps < minBps) :
    claimAligned c minBps = false := by
  unfold claimAligned
  have hNotLe : ¬ (minBps ≤ c.overlapBps) := Nat.not_le_of_gt hLow
  simp [hNotLe]

#print axioms hd_t09_claim_rejects_low_overlap

theorem hd_t10_all_claims_rejects_misaligned_head
    (c : WaczClaimCheck) (cs : List WaczClaimCheck) (minBps : Nat)
    (hBad : claimAligned c minBps = false) :
    allClaimsAligned (c :: cs) minBps = false := by
  unfold allClaimsAligned
  rw [hBad]
  simp

#print axioms hd_t10_all_claims_rejects_misaligned_head

theorem hd_t11_all_claims_monotonic_threshold
    (cs : List WaczClaimCheck) (loBps hiBps : Nat)
    (hLe : loBps ≤ hiBps)
    (hHi : allClaimsAligned cs hiBps = true) :
    allClaimsAligned cs loBps = true := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    unfold allClaimsAligned at hHi ⊢
    simp only [Bool.and_eq_true] at hHi ⊢
    rcases hHi with ⟨hHead, hTail⟩
    refine ⟨?_, ih hTail⟩
    unfold claimAligned at hHead ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hHead ⊢
    rcases hHead with ⟨⟨⟨⟨hUrl, hReq⟩, hNum⟩, hOv⟩, hPol⟩
    exact ⟨⟨⟨⟨hUrl, hReq⟩, hNum⟩, Nat.le_trans hLe hOv⟩, hPol⟩

#print axioms hd_t11_all_claims_monotonic_threshold

theorem hd_t12_verify_wacz_accept_soundness (st : WaczEnvelopeState)
    (hAcc : verifyWaczHandoff st = Verdict.accept) :
    validHandoffDebt st.predicateDebt = true ∧
    validHandoffDebt st.datapackageDebt = true ∧
    st.datapackageDebt = st.internalDebt ∧
    st.dsseVerified = true ∧
    st.digestsVerified = true ∧
    0 < st.claims.length ∧
    allClaimsAligned st.claims st.minOverlapBps = true := by
  unfold verifyWaczHandoff at hAcc
  split at hAcc
  · rename_i hCond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
    rcases hCond with ⟨⟨⟨⟨⟨hHd, hSync⟩, hDsse⟩, hDig⟩, hNonEmpty⟩, hClaims⟩
    have ⟨hEq12, hEq13⟩ := hd_t05_cross_layer_sync_transitive st hSync
    have hDpValid : validHandoffDebt st.datapackageDebt = true := by
      rw [hEq12]
      exact hHd
    exact ⟨hHd, hDpValid, hEq13, hDsse, hDig, hNonEmpty, hClaims⟩
  · contradiction

#print axioms hd_t12_verify_wacz_accept_soundness

end AlpLab.ProofGate.HandoffDebtWacz
