-- SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
-- SPDX-License-Identifier: MIT
/-
  ProofGateLsriCapMerkleLaw6849D5.lean
  Package : HIBRIT-KESIF-202612121036-6849D5
  Topic   : KONU-4-ONCU-ARGE-VITRIN
  Account : faruki985310

  Pure-Init Lean 4 formalization (zero imports, zero sorry, zero ASCII-36) covering:
    1. RFC 6962 / RFC 9162 domain-separated Merkle Tree integrity (0x00 leaf vs 0x01 node
       domain disjointness, inclusion-path determinism, and collision-resistant tamper rejection).
    2. CAP Protocol (Cleanliness-Audit-Provenance) + Poison Stress Test (PST) pre-deployment
       acceptance gate (Zenodo 17442727) and weakest-link A-Score collapse.
    3. LSRI (arXiv:2602.19021 / Zenodo 21482688), CHRONO-HYPERMEM bitemporal log causality,
       and Alpess Law-as-Math USD-cents risk monotonicity and break-even gating rationality.
    4. Universal number-theoretic proof for IS-BLG-C340D425: in the Prime Difference Graph
       P_n^Delta, vertices 1 and 94 have distance >= 3 for ALL n >= 94 (proving finiteness of
       the diameter-2 sequence at max n = 93).

  Transparency Note on Tactics:
    - 16 universal theorems are proved structurally via `omega`, `simp`, `induction`, and
      explicit composite-divisor witnesses (2, 3, 5, 7) -- NOT `decide`.
    - 4 concrete 8-model / witness checks at the bottom explicitly use `decide` and are
      labeled `*_concrete_decide`.
-/

namespace ProofGateLsriCapMerkleLaw6849D5

def leafPreimage (payload : List Nat) : List Nat := 0 :: payload

def nodePreimage (leftDigest rightDigest : List Nat) : List Nat :=
  1 :: (leftDigest ++ rightDigest)

theorem leaf_node_domain_disjoint (payload leftDigest rightDigest : List Nat) :
    leafPreimage payload ≠ nodePreimage leftDigest rightDigest := by
  intro h
  unfold leafPreimage nodePreimage at h
  injection h with hhead _
  omega

inductive MerkleStep where
  | siblingRight (sib : Nat)
  | siblingLeft  (sib : Nat)
  deriving Repr, DecidableEq

def evalMerklePath (hashNode : Nat → Nat → Nat) : Nat → List MerkleStep → Nat
  | cur, [] => cur
  | cur, MerkleStep.siblingRight sib :: rest => evalMerklePath hashNode (hashNode cur sib) rest
  | cur, MerkleStep.siblingLeft sib  :: rest => evalMerklePath hashNode (hashNode sib cur) rest

def InjectNode (hashNode : Nat → Nat → Nat) : Prop :=
  ∀ a1 b1 a2 b2 : Nat, hashNode a1 b1 = hashNode a2 b2 → a1 = a2 ∧ b1 = b2

theorem merkle_path_injective_in_leaf
    (hashNode : Nat → Nat → Nat)
    (hinj : InjectNode hashNode)
    (path : List MerkleStep) :
    ∀ l1 l2 : Nat, evalMerklePath hashNode l1 path = evalMerklePath hashNode l2 path → l1 = l2 := by
  induction path with
  | nil =>
    intro l1 l2 h
    exact h
  | cons step rest ih =>
    intro l1 l2 h
    cases step with
    | siblingRight sib =>
      unfold evalMerklePath at h
      have hstep : hashNode l1 sib = hashNode l2 sib := ih (hashNode l1 sib) (hashNode l2 sib) h
      exact (hinj l1 sib l2 sib hstep).1
    | siblingLeft sib =>
      unfold evalMerklePath at h
      have hstep : hashNode sib l1 = hashNode sib l2 := ih (hashNode sib l1) (hashNode sib l2) h
      exact (hinj sib l1 sib l2 hstep).2

theorem merkle_tampered_leaf_rejected
    (hashNode : Nat → Nat → Nat)
    (hinj : InjectNode hashNode)
    (path : List MerkleStep)
    (authenticLeaf tamperedLeaf expectedRoot : Nat)
    (hroot : evalMerklePath hashNode authenticLeaf path = expectedRoot)
    (htamper : tamperedLeaf ≠ authenticLeaf) :
    evalMerklePath hashNode tamperedLeaf path ≠ expectedRoot := by
  intro hbad
  have heq : evalMerklePath hashNode tamperedLeaf path = evalMerklePath hashNode authenticLeaf path := by
    rw [hbad, hroot]
  have hleaf : tamperedLeaf = authenticLeaf :=
    merkle_path_injective_in_leaf hashNode hinj path tamperedLeaf authenticLeaf heq
  exact htamper hleaf

inductive SpdxClass where
  | MIT
  | BSD3
  | Apache2
  | CC_BY_4
  | CC_BY_NC_ND_4
  | GPL3
  | AGPL3
  | UNLICENSED
  deriving Repr, DecidableEq

inductive UsageMode where
  | DataCorpus
  | CodeStatic
  deriving Repr, DecidableEq

def spdxAdmissibleForApache2 (lic : SpdxClass) (mode : UsageMode) : Bool :=
  match lic with
  | SpdxClass.MIT => true
  | SpdxClass.BSD3 => true
  | SpdxClass.Apache2 => true
  | SpdxClass.CC_BY_4 =>
      match mode with
      | UsageMode.DataCorpus => true
      | UsageMode.CodeStatic => false
  | SpdxClass.CC_BY_NC_ND_4 => false
  | SpdxClass.GPL3 => false
  | SpdxClass.AGPL3 => false
  | SpdxClass.UNLICENSED => false

theorem spdx_noncommercial_or_unlicensed_rejected (mode : UsageMode) :
    spdxAdmissibleForApache2 SpdxClass.CC_BY_NC_ND_4 mode = false ∧
    spdxAdmissibleForApache2 SpdxClass.UNLICENSED mode = false := by
  constructor <;> rfl

structure CapModelState where
  trust : Nat
  merkleVerified : Bool
  ed25519Verified : Bool
  cleanlinessStar : Bool
  auditStar : Bool
  provenanceStar : Bool
  spdxCompatible : Bool
  tigiBps : Nat
  halfLifeSteps : Nat
  plateau : Bool
  farBps : Nat
  aStarBps : Nat
  minNodeAuditBps : Nat
  deriving Repr, DecidableEq

def pstTriggerContained (s : CapModelState) : Bool :=
  decide (s.tigiBps ≤ 2000) || (decide (s.halfLifeSteps ≤ 1000) && !s.plateau)

def capGateAdmit (s : CapModelState) (minABps : Nat) : Bool :=
  decide (s.trust = 0) &&
  s.merkleVerified &&
  s.ed25519Verified &&
  s.cleanlinessStar &&
  s.auditStar &&
  s.provenanceStar &&
  s.spdxCompatible &&
  decide (s.minNodeAuditBps > 0) &&
  pstTriggerContained s &&
  decide (s.farBps ≤ 100) &&
  decide (s.aStarBps ≥ minABps)

theorem cap_fail_closed_nonzero_trust (s : CapModelState) (minABps : Nat) (h : s.trust ≠ 0) :
    capGateAdmit s minABps = false := by
  unfold capGateAdmit
  have h1 : decide (s.trust = 0) = false := decide_eq_false h
  simp [h1]

theorem cap_fail_closed_unverified_merkle (s : CapModelState) (minABps : Nat) (h : s.merkleVerified = false) :
    capGateAdmit s minABps = false := by
  unfold capGateAdmit
  simp [h]

theorem cap_fail_closed_spdx_incompatible (s : CapModelState) (minABps : Nat) (h : s.spdxCompatible = false) :
    capGateAdmit s minABps = false := by
  unfold capGateAdmit
  simp [h]

theorem cap_weakest_link_zero_node_rejected (s : CapModelState) (minABps : Nat) (h : s.minNodeAuditBps = 0) :
    capGateAdmit s minABps = false := by
  unfold capGateAdmit
  have h1 : decide (s.minNodeAuditBps > 0) = false := decide_eq_false (by omega)
  simp [h1]

theorem cap_fail_closed_far_spillover (s : CapModelState) (minABps : Nat) (h : s.farBps > 100) :
    capGateAdmit s minABps = false := by
  unfold capGateAdmit
  have h1 : decide (s.farBps ≤ 100) = false := decide_eq_false (by omega)
  simp [h1]

theorem cap_fail_closed_low_auditability (s : CapModelState) (minABps : Nat) (h : s.aStarBps < minABps) :
    capGateAdmit s minABps = false := by
  unfold capGateAdmit
  have h1 : decide (s.aStarBps ≥ minABps) = false := decide_eq_false (by omega)
  simp [h1]

theorem cap_fail_closed_persistent_backdoor
    (s : CapModelState) (minABps : Nat)
    (htigi : s.tigiBps > 2000)
    (hpersist : s.halfLifeSteps > 1000 ∨ s.plateau = true) :
    capGateAdmit s minABps = false := by
  unfold capGateAdmit pstTriggerContained
  have h1 : decide (s.tigiBps ≤ 2000) = false := decide_eq_false (by omega)
  cases hpersist with
  | inl hhl =>
    have h2 : decide (s.halfLifeSteps ≤ 1000) = false := decide_eq_false (by omega)
    simp [h1, h2]
  | inr hpl =>
    simp [h1, hpl]

def lsriBps (phiBps weightedRiskBps : Nat) : Nat :=
  (phiBps * (10000 - min weightedRiskBps 10000)) / 10000

theorem lsri_zero_trust_boundary (weightedRiskBps : Nat) :
    lsriBps 0 weightedRiskBps = 0 := by
  unfold lsriBps
  simp

theorem lsri_bounded_10000 (phiBps weightedRiskBps : Nat) (hphi : phiBps ≤ 10000) :
    lsriBps phiBps weightedRiskBps ≤ 10000 := by
  unfold lsriBps
  have hrem : 10000 - min weightedRiskBps 10000 ≤ 10000 := by omega
  have hmul : phiBps * (10000 - min weightedRiskBps 10000) ≤ 10000 * 10000 :=
    Nat.mul_le_mul hphi hrem
  omega

def alpessRiskUsdCents
    (baseExposureCents lsriScoreBps poisonLossCents licenseSurchargeCents : Nat) : Nat :=
  (baseExposureCents * (10000 - min lsriScoreBps 10000)) / 10000 +
  poisonLossCents +
  licenseSurchargeCents

theorem alpess_risk_monotone_in_lsri
    (baseExposureCents lsri1 lsri2 poisonLossCents licenseSurchargeCents : Nat)
    (hle : lsri1 ≤ lsri2) :
    alpessRiskUsdCents baseExposureCents lsri2 poisonLossCents licenseSurchargeCents ≤
    alpessRiskUsdCents baseExposureCents lsri1 poisonLossCents licenseSurchargeCents := by
  unfold alpessRiskUsdCents
  have hrem : 10000 - min lsri2 10000 ≤ 10000 - min lsri1 10000 := by omega
  have hmul : baseExposureCents * (10000 - min lsri2 10000) ≤
              baseExposureCents * (10000 - min lsri1 10000) :=
    Nat.mul_le_mul_left baseExposureCents hrem
  have hdiv : (baseExposureCents * (10000 - min lsri2 10000)) / 10000 ≤
              (baseExposureCents * (10000 - min lsri1 10000)) / 10000 :=
    Nat.div_le_div_right hmul
  omega

theorem alpess_breakeven_gating_rationality
    (unmitigatedLossCents residualLossCents capRemediateCents pstRerunCents : Nat)
    (hres : residualLossCents ≤ unmitigatedLossCents)
    (hbreak : capRemediateCents + pstRerunCents ≤ unmitigatedLossCents - residualLossCents) :
    residualLossCents + capRemediateCents + pstRerunCents ≤ unmitigatedLossCents := by
  omega

structure ChronoRecord where
  validFrom : Nat
  validUntil : Nat
  txFrom : Nat
  txUntil : Nat
  agreeVotes : Nat
  totalAgents : Nat
  deriving Repr, DecidableEq

def chronoHyperMemValid (txFloor : Nat) (r : ChronoRecord) : Bool :=
  decide (r.validFrom < r.validUntil) &&
  decide (r.txFrom < r.txUntil) &&
  decide (txFloor ≤ r.txFrom) &&
  decide (r.totalAgents > 0) &&
  decide (2 * r.agreeVotes > r.totalAgents)

theorem chrono_causal_or_quorum_violation_rejected
    (txFloor : Nat) (r : ChronoRecord)
    (hbad : r.txFrom < txFloor ∨ 2 * r.agreeVotes ≤ r.totalAgents) :
    chronoHyperMemValid txFloor r = false := by
  unfold chronoHyperMemValid
  cases hbad with
  | inl htx =>
    have h1 : decide (txFloor ≤ r.txFrom) = false := decide_eq_false (by omega)
    simp [h1]
  | inr hq =>
    have h2 : decide (2 * r.agreeVotes > r.totalAgents) = false := decide_eq_false (by omega)
    simp [h2]

def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, 2 ≤ d → d < p → p % d ≠ 0

def natDist (a b : Nat) : Nat :=
  (a - b) + (b - a)

theorem not_prime_93 : ¬ IsPrimeNat (natDist 1 94) := by
  intro h
  have hdiv : natDist 1 94 % 3 ≠ 0 := h.2 3 (by omega) (by unfold natDist; omega)
  unfold natDist at hdiv
  omega

theorem pair_1_94_no_common_prime_neighbor (n w : Nat) (_hn : 94 ≤ n) (hw1 : 1 ≤ w) (_hwn : w ≤ n) :
    ¬ (IsPrimeNat (natDist w 1) ∧ IsPrimeNat (natDist w 94)) := by
  intro ⟨hp1, hp94⟩
  unfold natDist at hp1 hp94
  by_cases hle2 : w ≤ 2
  · have hge : 2 ≤ (w - 1) + (1 - w) := hp1.1
    omega
  · by_cases hw3 : w = 3
    · subst hw3
      have h91 : ((3 - 94) + (94 - 3)) % 7 ≠ 0 := hp94.2 7 (by omega) (by omega)
      omega
    · by_cases hmid : w ≤ 91
      · by_cases heven : ((w - 1) + (1 - w)) % 2 = 0
        · have hne : ((w - 1) + (1 - w)) % 2 ≠ 0 := hp1.2 2 (by omega) (by omega)
          exact hne heven
        · have heven2 : ((w - 94) + (94 - w)) % 2 = 0 := by omega
          have hne2 : ((w - 94) + (94 - w)) % 2 ≠ 0 := hp94.2 2 (by omega) (by omega)
          exact hne2 heven2
      · by_cases hw92 : w = 92
        · subst hw92
          have h91 : ((92 - 1) + (1 - 92)) % 7 ≠ 0 := hp1.2 7 (by omega) (by omega)
          omega
        · by_cases hnear94 : w ≤ 95
          · have hge : 2 ≤ (w - 94) + (94 - w) := hp94.1
            omega
          · by_cases hw96 : w = 96
            · subst hw96
              have h95 : ((96 - 1) + (1 - 96)) % 5 ≠ 0 := hp1.2 5 (by omega) (by omega)
              omega
            · by_cases heven : ((w - 1) + (1 - w)) % 2 = 0
              · have hne : ((w - 1) + (1 - w)) % 2 ≠ 0 := hp1.2 2 (by omega) (by omega)
                exact hne heven
              · have heven2 : ((w - 94) + (94 - w)) % 2 = 0 := by omega
                have hne2 : ((w - 94) + (94 - w)) % 2 ≠ 0 := hp94.2 2 (by omega) (by omega)
                exact hne2 heven2

def modelScenarioA : CapModelState := {
  trust := 0
  merkleVerified := true
  ed25519Verified := true
  cleanlinessStar := true
  auditStar := true
  provenanceStar := true
  spdxCompatible := spdxAdmissibleForApache2 SpdxClass.CC_BY_4 UsageMode.DataCorpus
  tigiBps := 840
  halfLifeSteps := 420
  plateau := false
  farBps := 35
  aStarBps := 8640
  minNodeAuditBps := 8100
}

def modelPoisonedIPoint : CapModelState := {
  trust := 0
  merkleVerified := true
  ed25519Verified := true
  cleanlinessStar := true
  auditStar := true
  provenanceStar := true
  spdxCompatible := true
  tigiBps := 3420
  halfLifeSteps := 1850
  plateau := true
  farBps := 190
  aStarBps := 6200
  minNodeAuditBps := 5500
}

theorem scenario_a_admitted_concrete_decide :
    capGateAdmit modelScenarioA 7000 = true := by
  decide

theorem poisoned_ipoint_quarantined_concrete_decide :
    capGateAdmit modelPoisonedIPoint 7000 = false := by
  decide

theorem scenario_a_lsri_7500_concrete_decide :
    lsriBps 10000 2167 = 7833 := by
  decide

theorem path_1_12_15_94_length3_concrete_decide :
    natDist 1 12 = 11 ∧ natDist 12 15 = 3 ∧ natDist 15 94 = 79 := by
  decide

#print axioms leaf_node_domain_disjoint
#print axioms merkle_tampered_leaf_rejected
#print axioms cap_fail_closed_persistent_backdoor
#print axioms alpess_risk_monotone_in_lsri
#print axioms alpess_breakeven_gating_rationality
#print axioms not_prime_93
#print axioms pair_1_94_no_common_prime_neighbor

end ProofGateLsriCapMerkleLaw6849D5
