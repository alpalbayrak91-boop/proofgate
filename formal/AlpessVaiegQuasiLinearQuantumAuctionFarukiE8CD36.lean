-- SPDX-License-Identifier: MIT
set_option autoImplicit false

/-
  AlpessVaiegQuasiLinearQuantumAuctionFarukiE8CD36.lean
  Package: HIBRIT-KESIF-202612040735-E8CD36 | Topic: KONU-8-ALPESS-PLATFORM | Account: faruki985310
  Pure-Init Lean 4 (zero external imports, zero sorry, zero forbidden currency symbols; strictly USD / USD cents).
-/

namespace AlpessVaiegFarukiE8CD36

structure SupplyStep where
  stepId     : Nat
  carrierId  : Nat
  bundleMask : Nat
  leafDigest : Nat
  sandboxId  : Nat
  deriving DecidableEq, Repr

structure SignedReceipt where
  receiptId  : Nat
  stepId     : Nat
  carrierId  : Nat
  leafDigest : Nat
  ed25519Ok  : Bool
  merkleOk   : Bool
  deriving DecidableEq, Repr

def VaiegSupplyTransparent (steps : List SupplyStep) (receipts : List SignedReceipt) : Prop :=
  ∀ s : SupplyStep, s ∈ steps →
    ∃ r : SignedReceipt, r ∈ receipts ∧
      r.stepId = s.stepId ∧ r.carrierId = s.carrierId ∧
      r.leafDigest = s.leafDigest ∧ r.ed25519Ok = true ∧ r.merkleOk = true

def VaiegReceiptValid (trustedCarrier : Nat → Bool) (validLeaf : Nat → Bool) (r : SignedReceipt) : Prop :=
  trustedCarrier r.carrierId = true ∧ validLeaf r.leafDigest = true ∧
  r.ed25519Ok = true ∧ r.merkleOk = true

def VaiegSandboxSeparated (steps : List SupplyStep) : Prop :=
  ∀ s1 s2 : SupplyStep, s1 ∈ steps → s2 ∈ steps → s1.stepId ≠ s2.stepId → s1.sandboxId ≠ s2.sandboxId

inductive MerkleStep where
  | sibRight : Nat → MerkleStep
  | sibLeft  : Nat → MerkleStep
  deriving DecidableEq, Repr

def merkleFold (nodeHash : Nat → Nat → Nat) : Nat → List MerkleStep → Nat
  | cur, [] => cur
  | cur, MerkleStep.sibRight r :: rest => merkleFold nodeHash (nodeHash cur r) rest
  | cur, MerkleStep.sibLeft l :: rest  => merkleFold nodeHash (nodeHash l cur) rest

theorem thm01_vaieg_supply_and_merkle_sound
    (steps : List SupplyStep) (receipts : List SignedReceipt)
    (trustedCarrier validLeaf : Nat → Bool)
    (hTr : VaiegSupplyTransparent steps receipts)
    (hVal : ∀ r : SignedReceipt, r ∈ receipts → VaiegReceiptValid trustedCarrier validLeaf r)
    (s : SupplyStep) (hs : s ∈ steps) :
    trustedCarrier s.carrierId = true ∧ validLeaf s.leafDigest = true := by
  rcases hTr s hs with ⟨r, hrIn, _, hCid, hLeaf, _, _⟩
  rcases hVal r hrIn with ⟨hTc, hVl, _, _⟩
  rw [← hCid, ← hLeaf]
  exact ⟨hTc, hVl⟩

theorem thm02_rfc6962_merkle_append_subtree_consistency
    (nodeHash : Nat → Nat → Nat)
    (leafHash rightEpochRoot : Nat)
    (oldProof : List MerkleStep) :
    merkleFold nodeHash leafHash (oldProof ++ [MerkleStep.sibRight rightEpochRoot]) =
      nodeHash (merkleFold nodeHash leafHash oldProof) rightEpochRoot := by
  induction oldProof generalizing leafHash with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | sibRight r => exact ih (nodeHash leafHash r)
    | sibLeft l  => exact ih (nodeHash l leafHash)

def ed25519PrimeOrderL : Nat := 2 ^ 252 + 27742317777372353535851937790883648493

inductive CarrierPermit where
  | K1 : CarrierPermit
  | L1 : CarrierPermit
  | K2 : CarrierPermit
  | K3 : CarrierPermit
  deriving DecidableEq, Repr

def permitCommercialAllowed : CarrierPermit → Bool
  | CarrierPermit.K1 => true
  | CarrierPermit.L1 => true
  | CarrierPermit.K2 => false
  | CarrierPermit.K3 => false

structure Zenodo20109048BidGateInput where
  domainTag      : Nat
  zenodoRecordId : Nat
  pdfBytes       : Nat
  permit         : CarrierPermit
  sigCurveValid  : Bool
  scalarS        : Nat
  nonce          : Nat
  prevMaxNonce   : Nat
  validFrom      : Nat
  validTo        : Nat
  eventTime      : Nat
  txTime         : Nat
  headTxTime     : Nat
  deriving DecidableEq, Repr

def admitZenodo20109048Bid (g : Zenodo20109048BidGateInput) : Bool :=
  (g.domainTag == 20109048) &&
  (g.zenodoRecordId == 20109048) &&
  (g.pdfBytes == 1452305) &&
  permitCommercialAllowed g.permit &&
  g.sigCurveValid &&
  decide (g.scalarS < ed25519PrimeOrderL) &&
  decide (g.prevMaxNonce < g.nonce) &&
  decide (g.validFrom < g.validTo) &&
  decide (g.validFrom ≤ g.eventTime) &&
  decide (g.eventTime ≤ g.validTo) &&
  decide (g.headTxTime ≤ g.txTime)

theorem thm03_edge_guard_blocks_malleable_k2k3_and_replay
    (g : Zenodo20109048BidGateInput)
    (hBad : ed25519PrimeOrderL ≤ g.scalarS ∨
            g.permit = CarrierPermit.K2 ∨
            g.permit = CarrierPermit.K3 ∨
            g.nonce ≤ g.prevMaxNonce) :
    admitZenodo20109048Bid g = false := by
  unfold admitZenodo20109048Bid
  rcases hBad with hMal | hK2 | hK3 | hRep
  · have hNot : ¬ (g.scalarS < ed25519PrimeOrderL) := by omega
    simp [hNot]
  · simp [hK2, permitCommercialAllowed]
  · simp [hK3, permitCommercialAllowed]
  · have hNot : ¬ (g.prevMaxNonce < g.nonce) := by omega
    simp [hNot]

def cheVcgPayment (qualValRep rivalBestScore : Int) : Int :=
  qualValRep - rivalBestScore

def cheVcgCarrierUtility (won : Bool) (qualValRep rivalBestScore trueCostAtQ : Int) : Int :=
  if won then cheVcgPayment qualValRep rivalBestScore - trueCostAtQ else 0

theorem thm04_che_4d_quasilinear_scoring_vcg_joint_dsic
    (winStar winDev : Bool)
    (qualStar costStar qualDev pDev costDev rivalBestScore : Int)
    (hQStarOpt : qualDev - costDev ≤ qualStar - costStar)
    (hWinStar  : winStar = true → rivalBestScore ≤ qualStar - costStar)
    (hLoseStar : winStar = false → qualStar - costStar ≤ rivalBestScore)
    (hWinDev   : winDev = true → rivalBestScore ≤ qualDev - pDev) :
    cheVcgCarrierUtility winDev qualDev rivalBestScore costDev ≤
      cheVcgCarrierUtility winStar qualStar rivalBestScore costStar := by
  cases winStar <;> cases winDev
  · simp [cheVcgCarrierUtility]
  · simp [cheVcgCarrierUtility, cheVcgPayment]
    have hL := hLoseStar rfl
    omega
  · simp [cheVcgCarrierUtility, cheVcgPayment]
    have hW := hWinStar rfl
    omega
  · simp [cheVcgCarrierUtility, cheVcgPayment]
    have _ := hWinDev rfl
    omega

theorem thm05_che_4d_scoring_vcg_individual_rationality
    (winStar : Bool) (qualStar costStar rivalBestScore : Int)
    (hWinStar : winStar = true → rivalBestScore ≤ qualStar - costStar) :
    0 ≤ cheVcgCarrierUtility winStar qualStar rivalBestScore costStar := by
  cases winStar with
  | false => simp [cheVcgCarrierUtility]
  | true =>
    simp [cheVcgCarrierUtility, cheVcgPayment]
    have hW := hWinStar rfl
    omega

def entangledBidderUtility
    (won : Bool) (qualRep rivalBestScore trueCost gammaBps crossGainBpsUnit : Int) : Int :=
  if won then (qualRep - rivalBestScore - trueCost) + gammaBps * crossGainBpsUnit else 0

theorem thm06_zhao_p10_entangled_externality_breaks_naive_vcg :
    ∃ (qualStar costStar pDev rivalBest gammaBps crossUnit : Int),
      qualStar - costStar < rivalBest ∧
      rivalBest ≤ qualStar - pDev ∧
      5000 ≤ gammaBps ∧
      0 < crossUnit ∧
      entangledBidderUtility false qualStar rivalBest costStar gammaBps crossUnit <
        entangledBidderUtility true qualStar rivalBest costStar gammaBps crossUnit := by
  refine ⟨10000, 8000, 7500, 2200, 5000, 1, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [entangledBidderUtility]

def krausConvexMix4
    (w0 : Int × Int × Int × Int) (w1 : Int × Int × Int × Int) (mixBps : Int) :
    Int × Int × Int × Int :=
  let stay := 10000 - mixBps
  ( stay * w0.1 + mixBps * w1.1,
    stay * w0.2.1 + mixBps * w1.2.1,
    stay * w0.2.2.1 + mixBps * w1.2.2.1,
    stay * w0.2.2.2 + mixBps * w1.2.2.2 )

theorem thm07_kraus_convex_simplex_conservation
    (a0 b0 c0 d0 a1 b1 c1 d1 mixBps : Int)
    (h0 : a0 + b0 + c0 + d0 = 10000)
    (h1 : a1 + b1 + c1 + d1 = 10000) :
    let u := krausConvexMix4 (a0, b0, c0, d0) (a1, b1, c1, d1) mixBps
    u.1 + u.2.1 + u.2.2.1 + u.2.2.2 = 10000 * 10000 := by
  dsimp only [krausConvexMix4]
  have hFactor :
      ((10000 - mixBps) * a0 + mixBps * a1) +
      ((10000 - mixBps) * b0 + mixBps * b1) +
      ((10000 - mixBps) * c0 + mixBps * c1) +
      ((10000 - mixBps) * d0 + mixBps * d1) =
      (10000 - mixBps) * (a0 + b0 + c0 + d0) + mixBps * (a1 + b1 + c1 + d1) := by
    rw [Int.mul_add, Int.mul_add, Int.mul_add]
    rw [Int.mul_add, Int.mul_add, Int.mul_add]
    omega
  rw [hFactor, h0, h1]
  have hComb : (10000 - mixBps) * 10000 + mixBps * 10000 = ((10000 - mixBps) + mixBps) * 10000 := by
    rw [Int.add_mul]
  rw [hComb]
  omega

theorem thm08_zenodo_table2_weights_strictly_positive_simplex
    (mixBps : Int) (hLo : 0 ≤ mixBps) (hHi : mixBps ≤ 10000) :
    let u := krausConvexMix4 (4000, 2500, 2000, 1500) (3500, 3000, 2500, 1000) mixBps
    0 < u.1 ∧ 0 < u.2.1 ∧ 0 < u.2.2.1 ∧ 0 < u.2.2.2 ∧
    u.1 + u.2.1 + u.2.2.1 + u.2.2.2 = 100000000 := by
  dsimp only [krausConvexMix4]
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

structure ScoredCorridorBundle where
  carrierId  : Nat
  laneMask   : Nat
  scoreCents : Int
  deriving DecidableEq, Repr

def laneDisjoint (m1 m2 : Nat) : Bool := (m1 &&& m2) == 0

def disjointAgainstAll (m : Nat) : List ScoredCorridorBundle → Bool
  | [] => true
  | b :: bs => laneDisjoint m b.laneMask && disjointAgainstAll m bs

def validCorridorPacking : List ScoredCorridorBundle → Bool
  | [] => true
  | b :: bs => decide (0 < b.laneMask) && disjointAgainstAll b.laneMask bs && validCorridorPacking bs

def totalCheScore : List ScoredCorridorBundle → Int
  | [] => 0
  | b :: bs => if 0 ≤ b.scoreCents then b.scoreCents + totalCheScore bs else totalCheScore bs

def solveWdpOverCandidates : List (List ScoredCorridorBundle) → Int
  | [] => 0
  | cand :: rest =>
    let bestRest := solveWdpOverCandidates rest
    if validCorridorPacking cand then
      let sCand := totalCheScore cand
      if bestRest ≤ sCand then sCand else bestRest
    else
      bestRest

theorem thm09_omega_che_score_wdp_optimality
    (cands : List (List ScoredCorridorBundle)) (c : List ScoredCorridorBundle)
    (hMem : c ∈ cands) (hValid : validCorridorPacking c = true) :
    totalCheScore c ≤ solveWdpOverCandidates cands := by
  induction cands with
  | nil => cases hMem
  | cons hd tl ih =>
    unfold solveWdpOverCandidates
    cases hMem with
    | head =>
      simp only [hValid, ite_true]
      by_cases hLe : solveWdpOverCandidates tl ≤ totalCheScore c <;> simp [hLe] <;> omega
    | tail _ hTl =>
      have hSub := ih hTl
      cases hHd : validCorridorPacking hd with
      | false => simp; exact hSub
      | true =>
        simp only [ite_true]
        by_cases hLe : solveWdpOverCandidates tl ≤ totalCheScore hd <;> simp [hLe] <;> omega

def che4DScoreScaled (reserveCents priceCents wQ wE wS qVal eVal sVal : Int) : Int :=
  10000 * (reserveCents - priceCents) + wQ * qVal + wE * eVal + wS * sVal

theorem thm10_decoherent_che_score_reduces_to_reverse_vcg
    (reserveCents priceCents qVal eVal sVal : Int) :
    che4DScoreScaled reserveCents priceCents 0 0 0 qVal eVal sVal =
      10000 * (reserveCents - priceCents) := by
  unfold che4DScoreScaled
  omega

def omegaB3Closed : Nat → Int
  | 0 => 1
  | 1 => 1
  | m + 2 =>
    let mi : Int := (m : Int)
    16 * ((4 : Int) ^ m)
      - 9 * (mi + 2) * ((3 : Int) ^ m)
      + 3 * (mi + 2) * (mi + 1) * ((2 : Int) ^ m)
      - (mi + 2) * (mi + 1) * mi

def omegaB3Dp : Nat → Nat → Nat → Nat → Nat
  | 0, c1, c2, c3 =>
    if (c1 == 0 || 2 ≤ c1) && (c2 == 0 || 2 ≤ c2) && (c3 == 0 || 2 ≤ c3) then 1 else 0
  | n + 1, c1, c2, c3 =>
    omegaB3Dp n c1 c2 c3 +
    omegaB3Dp n (Nat.min 2 (c1 + 1)) c2 c3 +
    omegaB3Dp n c1 (Nat.min 2 (c2 + 1)) c3 +
    omegaB3Dp n c1 c2 (Nat.min 2 (c3 + 1))

theorem b3_p3_pos_term (mi p3 : Int) :
    36 * ((mi + 2) * p3) - 9 * (mi + 3) * (3 * p3) = (9 * mi - 9) * p3 := by
  have hA : 36 * ((mi + 2) * p3) = (36 * mi + 72) * p3 := by
    calc
      36 * ((mi + 2) * p3) = (36 * (mi + 2)) * p3 := by
        rw [← Int.mul_assoc 36 (mi + 2) p3]
      _ = (36 * mi + 72) * p3 := by
        have hLin : 36 * (mi + 2) = 36 * mi + 72 := by omega
        rw [hLin]
  have hB : 9 * (mi + 3) * (3 * p3) = (27 * mi + 81) * p3 := by
    calc
      9 * (mi + 3) * (3 * p3) = ((9 * (mi + 3)) * 3) * p3 := by
        rw [← Int.mul_assoc (9 * (mi + 3)) 3 p3]
      _ = (27 * mi + 81) * p3 := by
        have hLin : (9 * (mi + 3)) * 3 = 27 * mi + 81 := by omega
        rw [hLin]
  rw [hA, hB, ← Int.sub_mul]
  have hC : (36 * mi + 72) - (27 * mi + 81) = 9 * mi - 9 := by omega
  rw [hC]

theorem b3_poly_quad1 (mi : Int) :
    6 * ((mi + 3) * (mi + 2)) = 6 * (mi * mi) + 30 * mi + 36 := by
  have h1 : (mi + 3) * (mi + 2) = mi * (mi + 2) + 3 * (mi + 2) := by rw [Int.add_mul]
  have h2 : mi * (mi + 2) = mi * mi + mi * 2 := by rw [Int.mul_add]
  rw [h1, h2]
  omega

theorem b3_poly_quad2 (mi : Int) :
    12 * ((mi + 2) * (mi + 1)) = 12 * (mi * mi) + 36 * mi + 24 := by
  have h1 : (mi + 2) * (mi + 1) = mi * (mi + 1) + 2 * (mi + 1) := by rw [Int.add_mul]
  have h2 : mi * (mi + 1) = mi * mi + mi * 1 := by rw [Int.mul_add]
  rw [h1, h2]
  omega

theorem b3_p2_term (mi p2 : Int) :
    3 * (mi + 3) * (mi + 2) * (2 * p2) - 12 * ((mi + 2) * (mi + 1) * p2) =
      (-6 * (mi * mi) - 6 * mi + 12) * p2 := by
  have hA : 3 * (mi + 3) * (mi + 2) * (2 * p2) = (6 * (mi * mi) + 30 * mi + 36) * p2 := by
    calc
      3 * (mi + 3) * (mi + 2) * (2 * p2)
        = ((3 * (mi + 3) * (mi + 2)) * 2) * p2 := by
            rw [← Int.mul_assoc (3 * (mi + 3) * (mi + 2)) 2 p2]
      _ = (6 * ((mi + 3) * (mi + 2))) * p2 := by
            have hRearr : (3 * (mi + 3) * (mi + 2)) * 2 = 6 * ((mi + 3) * (mi + 2)) := by
              calc
                (3 * (mi + 3) * (mi + 2)) * 2
                  = 2 * (3 * (mi + 3) * (mi + 2)) := by rw [Int.mul_comm]
                _ = 2 * (3 * ((mi + 3) * (mi + 2))) := by rw [Int.mul_assoc 3 (mi + 3) (mi + 2)]
                _ = (2 * 3) * ((mi + 3) * (mi + 2)) := by rw [← Int.mul_assoc 2 3 ((mi + 3) * (mi + 2))]
                _ = 6 * ((mi + 3) * (mi + 2)) := rfl
            rw [hRearr]
      _ = (6 * (mi * mi) + 30 * mi + 36) * p2 := by rw [b3_poly_quad1 mi]
  have hB : 12 * ((mi + 2) * (mi + 1) * p2) = (12 * (mi * mi) + 36 * mi + 24) * p2 := by
    calc
      12 * ((mi + 2) * (mi + 1) * p2)
        = (12 * ((mi + 2) * (mi + 1))) * p2 := by
            rw [← Int.mul_assoc 12 ((mi + 2) * (mi + 1)) p2]
      _ = (12 * (mi * mi) + 36 * mi + 24) * p2 := by rw [b3_poly_quad2 mi]
  rw [hA, hB, ← Int.sub_mul]
  have hC : (6 * (mi * mi) + 30 * mi + 36) - (12 * (mi * mi) + 36 * mi + 24) =
      -6 * (mi * mi) - 6 * mi + 12 := by omega
  rw [hC]

theorem b3_cubic_diff (mi : Int) :
    4 * ((mi + 2) * (mi + 1) * mi) - (mi + 3) * (mi + 2) * (mi + 1) =
      3 * (mi * mi * mi) + 6 * (mi * mi) - 3 * mi - 6 := by
  have hCommon :
      4 * ((mi + 2) * (mi + 1) * mi) - (mi + 3) * (mi + 2) * (mi + 1) =
        ((mi + 2) * (mi + 1)) * (4 * mi - (mi + 3)) := by
    have hL : 4 * ((mi + 2) * (mi + 1) * mi) = ((mi + 2) * (mi + 1)) * (4 * mi) := by
      calc
        4 * ((mi + 2) * (mi + 1) * mi)
          = ((mi + 2) * (mi + 1) * mi) * 4 := by rw [Int.mul_comm]
        _ = ((mi + 2) * (mi + 1)) * (mi * 4) := by rw [Int.mul_assoc]
        _ = ((mi + 2) * (mi + 1)) * (4 * mi) := by rw [Int.mul_comm mi 4]
    have hR : (mi + 3) * (mi + 2) * (mi + 1) = ((mi + 2) * (mi + 1)) * (mi + 3) := by
      calc
        (mi + 3) * (mi + 2) * (mi + 1)
          = (mi + 3) * ((mi + 2) * (mi + 1)) := by rw [Int.mul_assoc]
        _ = ((mi + 2) * (mi + 1)) * (mi + 3) := by rw [Int.mul_comm]
    rw [hL, hR, ← Int.mul_sub]
  rw [hCommon]
  have hSub : 4 * mi - (mi + 3) = 3 * mi - 3 := by omega
  have hQ : (mi + 2) * (mi + 1) = mi * mi + 3 * mi + 2 := by
    rw [Int.add_mul, Int.mul_add]
    omega
  rw [hSub, hQ, Int.mul_sub]
  have hM1 : (mi * mi + 3 * mi + 2) * (3 * mi) = 3 * (mi * mi * mi) + 9 * (mi * mi) + 6 * mi := by
    rw [Int.add_mul, Int.add_mul]
    have ha : (mi * mi) * (3 * mi) = 3 * (mi * mi * mi) := by
      calc
        (mi * mi) * (3 * mi) = (3 * mi) * (mi * mi) := by rw [Int.mul_comm]
        _ = 3 * (mi * (mi * mi)) := by rw [Int.mul_assoc]
        _ = 3 * (mi * mi * mi) := by rw [← Int.mul_assoc mi mi mi]
    have hb : (3 * mi) * (3 * mi) = 9 * (mi * mi) := by
      calc
        (3 * mi) * (3 * mi) = ((3 * mi) * 3) * mi := by rw [← Int.mul_assoc]
        _ = (3 * (3 * mi)) * mi := by rw [Int.mul_comm (3 * mi) 3]
        _ = ((3 * 3) * mi) * mi := by rw [← Int.mul_assoc 3 3 mi]
        _ = (9 * mi) * mi := rfl
        _ = 9 * (mi * mi) := by rw [Int.mul_assoc 9 mi mi]
    have hc : 2 * (3 * mi) = 6 * mi := by
      rw [← Int.mul_assoc]
      rfl
    rw [ha, hb, hc]
  have hM2 : (mi * mi + 3 * mi + 2) * 3 = 3 * (mi * mi) + 9 * mi + 6 := by
    rw [Int.add_mul, Int.add_mul, Int.mul_comm (mi * mi) 3]
    have h33 : 3 * mi * 3 = 9 * mi := by omega
    rw [h33]
    omega
  rw [hM1, hM2]
  omega

theorem b3_step_algebra (mi p4 p3 p2 : Int) :
    (16 * (4 * p4) - 9 * (mi + 3) * (3 * p3) + 3 * (mi + 3) * (mi + 2) * (2 * p2) -
      (mi + 3) * (mi + 2) * (mi + 1)) -
    4 * (16 * p4 - 9 * (mi + 2) * p3 + 3 * (mi + 2) * (mi + 1) * p2 -
      (mi + 2) * (mi + 1) * mi) =
    (9 * mi - 9) * p3 + (-6 * (mi * mi) - 6 * mi + 12) * p2 +
      (3 * (mi * mi * mi) + 6 * (mi * mi) - 3 * mi - 6) := by
  have h64a : 16 * (4 * p4) = 64 * p4 := by rw [← Int.mul_assoc 16 4 p4]; rfl
  have h64b : 4 * (16 * p4) = 64 * p4 := by rw [← Int.mul_assoc 4 16 p4]; rfl
  have h36 : 4 * (9 * ((mi + 2) * p3)) = 36 * ((mi + 2) * p3) := by
    rw [← Int.mul_assoc 4 9 ((mi + 2) * p3)]; rfl
  have h12 : 4 * (3 * ((mi + 2) * (mi + 1) * p2)) = 12 * ((mi + 2) * (mi + 1) * p2) := by
    rw [← Int.mul_assoc 4 3 ((mi + 2) * (mi + 1) * p2)]; rfl
  have hAssoc3 : 9 * (mi + 2) * p3 = 9 * ((mi + 2) * p3) := by rw [Int.mul_assoc]
  have hAssoc2 : 3 * (mi + 2) * (mi + 1) * p2 = 3 * ((mi + 2) * (mi + 1) * p2) := by
    rw [Int.mul_assoc 3 (mi + 2) (mi + 1), Int.mul_assoc 3 ((mi + 2) * (mi + 1)) p2]
  rw [h64a, hAssoc3, hAssoc2]
  have hDist4 :
      4 * (16 * p4 - 9 * ((mi + 2) * p3) + 3 * ((mi + 2) * (mi + 1) * p2) -
        (mi + 2) * (mi + 1) * mi) =
      64 * p4 - 36 * ((mi + 2) * p3) + 12 * ((mi + 2) * (mi + 1) * p2) -
        4 * ((mi + 2) * (mi + 1) * mi) := by
    rw [Int.mul_sub, Int.mul_add, Int.mul_sub, h64b, h36, h12]
  rw [hDist4]
  have hT3 := b3_p3_pos_term mi p3
  have hT2 := b3_p2_term mi p2
  have hTC := b3_cubic_diff mi
  omega

theorem thm11_omega_b3_universal_step_recurrence (m : Nat) :
    let mi : Int := (m : Int)
    omegaB3Closed (m + 3) - 4 * omegaB3Closed (m + 2) =
      (9 * mi - 9) * ((3 : Int) ^ m) +
      (-6 * (mi * mi) - 6 * mi + 12) * ((2 : Int) ^ m) +
      (3 * (mi * mi * mi) + 6 * (mi * mi) - 3 * mi - 6) := by
  dsimp only [omegaB3Closed]
  have hCast : ((m + 1 : Nat) : Int) = (m : Int) + 1 := rfl
  have hPow4 : (4 : Int) ^ (m + 1) = 4 * ((4 : Int) ^ m) := by rw [Int.pow_succ]; omega
  have hPow3 : (3 : Int) ^ (m + 1) = 3 * ((3 : Int) ^ m) := by rw [Int.pow_succ]; omega
  have hPow2 : (2 : Int) ^ (m + 1) = 2 * ((2 : Int) ^ m) := by rw [Int.pow_succ]; omega
  rw [hCast, hPow4, hPow3, hPow2]
  have hShift2 : ((m : Int) + 1 + 2) = (m : Int) + 3 := by omega
  have hShift1 : ((m : Int) + 1 + 1) = (m : Int) + 2 := by omega
  rw [hShift2, hShift1]
  exact b3_step_algebra (m : Int) ((4 : Int) ^ m) ((3 : Int) ^ m) ((2 : Int) ^ m)

theorem thm12_omega_b3_dp_closed_finite_decide :
    [omegaB3Dp 0 0 0 0, omegaB3Dp 1 0 0 0, omegaB3Dp 2 0 0 0, omegaB3Dp 3 0 0 0,
     omegaB3Dp 4 0 0 0, omegaB3Dp 5 0 0 0, omegaB3Dp 6 0 0 0] =
    [1, 1, 4, 13, 52, 229, 1042] ∧
    [omegaB3Closed 0, omegaB3Closed 1, omegaB3Closed 2, omegaB3Closed 3,
     omegaB3Closed 4, omegaB3Closed 5, omegaB3Closed 6, omegaB3Closed 7,
     omegaB3Closed 8, omegaB3Closed 9, omegaB3Closed 10] =
    [1, 1, 4, 13, 52, 229, 1042, 4897, 23464, 112141, 526486] := by
  decide

def packKeyRadix10000 (cohort mixBps : Nat) : Nat := cohort * 10000 + mixBps
def packKeyRadix10001 (cohort mixBps : Nat) : Nat := cohort * 10001 + mixBps

theorem thm13_chrono_key_collision_at_10000_and_injective_at_10001
    (c1 m1 c2 m2 : Nat) (hm1 : m1 ≤ 10000) (hm2 : m2 ≤ 10000) :
    packKeyRadix10000 0 10000 = packKeyRadix10000 1 0 ∧
    (packKeyRadix10001 c1 m1 = packKeyRadix10001 c2 m2 → c1 = c2 ∧ m1 = m2) := by
  unfold packKeyRadix10000 packKeyRadix10001
  refine ⟨by omega, ?_⟩
  intro hEq
  omega

def bitemporalCacheHitValid
    (validFrom validTo entryTx eventTime queryTx headTx : Nat) : Bool :=
  decide (headTx ≤ queryTx) &&
  decide (entryTx ≤ queryTx) &&
  decide (validFrom < validTo) &&
  decide (validFrom ≤ eventTime) &&
  decide (eventTime ≤ validTo)

theorem thm14_chrono_bitemporal_cutover_evicts_stale_window
    (validFrom validTo entryTx eventTime queryTx headTx : Nat)
    (hCutover : validTo < eventTime ∨ queryTx < headTx) :
    bitemporalCacheHitValid validFrom validTo entryTx eventTime queryTx headTx = false := by
  unfold bitemporalCacheHitValid
  cases hCutover with
  | inl hEv =>
    have hNot : ¬ (eventTime ≤ validTo) := by omega
    simp [hNot]
  | inr hTx =>
    have hNot : ¬ (headTx ≤ queryTx) := by omega
    simp [hNot]

def quantizeBpsToCents (scaledVal : Int) : Int := (scaledVal + 5000) / 10000

theorem thm15_chrono_quantization_within_half_cent_and_zero_memo_drift
    (scaledVal memoVal freshVal : Int) (hit : Bool)
    (hCoherent : hit = true → memoVal = freshVal) :
    -5000 ≤ quantizeBpsToCents scaledVal * 10000 - scaledVal ∧
    quantizeBpsToCents scaledVal * 10000 - scaledVal ≤ 5000 ∧
    (if hit then memoVal else freshVal) - freshVal = 0 := by
  unfold quantizeBpsToCents
  refine ⟨by omega, by omega, ?_⟩
  cases hit with
  | false => simp
  | true =>
    have hEq := hCoherent rfl
    simp [hEq]

inductive MultimodalRegime where
  | CMR_ROAD              : MultimodalRegime
  | HAGUE_VISBY_MARITIME  : MultimodalRegime
  | COTIF_CIM_RAIL        : MultimodalRegime
  | MONTREAL_AIR_PRE_2024 : MultimodalRegime
  | MONTREAL_AIR          : MultimodalRegime
  deriving DecidableEq, Repr

def minI (a b : Int) : Int := if a ≤ b then a else b
def maxI (a b : Int) : Int := if a ≤ b then b else a

def regimeCapBreakable : MultimodalRegime → Bool
  | MultimodalRegime.CMR_ROAD              => true
  | MultimodalRegime.HAGUE_VISBY_MARITIME  => true
  | MultimodalRegime.COTIF_CIM_RAIL        => true
  | MultimodalRegime.MONTREAL_AIR_PRE_2024 => false
  | MultimodalRegime.MONTREAL_AIR          => false

def statutoryDamageCapCents (r : MultimodalRegime) (damagedKg damagedPkgs : Int) : Int :=
  let kg := maxI 0 damagedKg
  let pk := maxI 0 damagedPkgs
  match r with
  | MultimodalRegime.CMR_ROAD              => 1119 * kg
  | MultimodalRegime.HAGUE_VISBY_MARITIME  => maxI (269 * kg) (89556 * pk)
  | MultimodalRegime.COTIF_CIM_RAIL        => 2284 * kg
  | MultimodalRegime.MONTREAL_AIR_PRE_2024 => 2955 * kg
  | MultimodalRegime.MONTREAL_AIR          => 3493 * kg

structure MultimodalViolation where
  regime                 : MultimodalRegime
  willfulMisconduct      : Bool
  gammaBps               : Int
  collusionSlopeCents    : Int
  forfeitedBondCents     : Int
  commercialPermitValid  : Bool
  unlicensedFineCents    : Int
  damagedKg              : Int
  damagedPackages        : Int
  claimedDamageCents     : Int
  slaDelayCents          : Int
  contractedFreightCents : Int
  deriving DecidableEq, Repr

def multimodalDamagePenaltyCents (v : MultimodalViolation) : Int :=
  let claimPos := maxI 0 v.claimedDamageCents
  let cap := statutoryDamageCapCents v.regime v.damagedKg v.damagedPackages
  if v.willfulMisconduct && regimeCapBreakable v.regime then
    claimPos
  else
    minI claimPos cap

def multimodalDelayPenaltyCents (v : MultimodalViolation) : Int :=
  minI (maxI 0 v.slaDelayCents) (maxI 0 v.contractedFreightCents)

def multimodalCollusionPenaltyCents (v : MultimodalViolation) : Int :=
  if 5000 ≤ v.gammaBps then
    (v.gammaBps - 4999) * maxI 0 v.collusionSlopeCents + maxI 0 v.forfeitedBondCents
  else
    0

def multimodalPermitPenaltyCents (v : MultimodalViolation) : Int :=
  if v.commercialPermitValid then 0 else maxI 0 v.unlicensedFineCents

def multimodalRawPenaltyCents (v : MultimodalViolation) : Int :=
  multimodalCollusionPenaltyCents v +
  multimodalPermitPenaltyCents v +
  multimodalDamagePenaltyCents v +
  multimodalDelayPenaltyCents v

def alpessMultimodalPenaltyCents (v : MultimodalViolation) (escrowCents : Int) : Int :=
  minI (multimodalRawPenaltyCents v) (maxI 0 escrowCents)

theorem statutoryCap_nonneg (r : MultimodalRegime) (kg pk : Int) :
    0 ≤ statutoryDamageCapCents r kg pk := by
  unfold statutoryDamageCapCents maxI
  cases r <;> by_cases hk : 0 ≤ kg <;> by_cases hp : 0 ≤ pk <;> simp [hk, hp] <;> omega

theorem damagePen_nonneg (v : MultimodalViolation) : 0 ≤ multimodalDamagePenaltyCents v := by
  have hCap := statutoryCap_nonneg v.regime v.damagedKg v.damagedPackages
  unfold multimodalDamagePenaltyCents minI maxI
  cases hw : v.willfulMisconduct && regimeCapBreakable v.regime
  · simp only [Bool.false_eq_true, ite_false]
    by_cases hc : 0 ≤ v.claimedDamageCents <;> simp [hc]
    · by_cases hle : v.claimedDamageCents ≤ statutoryDamageCapCents v.regime v.damagedKg v.damagedPackages <;>
        simp [hle] <;> omega
    · have h0 : 0 ≤ statutoryDamageCapCents v.regime v.damagedKg v.damagedPackages := hCap
      simp [h0]
  · simp only [ite_true]
    by_cases hc : 0 ≤ v.claimedDamageCents <;> simp [hc] <;> omega

theorem delayPen_nonneg (v : MultimodalViolation) : 0 ≤ multimodalDelayPenaltyCents v := by
  unfold multimodalDelayPenaltyCents minI maxI
  by_cases hd : 0 ≤ v.slaDelayCents <;> by_cases hf : 0 ≤ v.contractedFreightCents <;>
    simp [hd, hf] <;> omega

theorem collusionPen_nonneg (v : MultimodalViolation) : 0 ≤ multimodalCollusionPenaltyCents v := by
  unfold multimodalCollusionPenaltyCents maxI
  by_cases hg : 5000 ≤ v.gammaBps
  · simp only [hg, ite_true]
    have h1 : 0 ≤ (v.gammaBps - 4999) * (if 0 ≤ v.collusionSlopeCents then v.collusionSlopeCents else 0) := by
      by_cases hs : 0 ≤ v.collusionSlopeCents
      · simp only [hs, ite_true]; exact Int.mul_nonneg (by omega) hs
      · simp [hs]
    have h2 : 0 ≤ (if 0 ≤ v.forfeitedBondCents then v.forfeitedBondCents else 0) := by
      by_cases hb : 0 ≤ v.forfeitedBondCents <;> simp [hb] <;> omega
    omega
  · simp [hg]

theorem permitPen_nonneg (v : MultimodalViolation) : 0 ≤ multimodalPermitPenaltyCents v := by
  unfold multimodalPermitPenaltyCents maxI
  cases v.commercialPermitValid <;> by_cases hp : 0 ≤ v.unlicensedFineCents <;> simp [hp] <;> omega

theorem thm16_montreal_unbreakable_vs_cmr_willful_breakability
    (vAir vRoad : MultimodalViolation)
    (hAirReg  : vAir.regime = MultimodalRegime.MONTREAL_AIR)
    (hRoadReg : vRoad.regime = MultimodalRegime.CMR_ROAD)
    (hAirWill : vAir.willfulMisconduct = true)
    (hRoadWill : vRoad.willfulMisconduct = true)
    (hKgAir   : 0 ≤ vAir.damagedKg)
    (hClaimAir : 3493 * vAir.damagedKg ≤ vAir.claimedDamageCents)
    (hClaimRoad : 0 ≤ vRoad.claimedDamageCents) :
    multimodalDamagePenaltyCents vAir = 3493 * vAir.damagedKg ∧
    multimodalDamagePenaltyCents vRoad = vRoad.claimedDamageCents := by
  constructor
  · unfold multimodalDamagePenaltyCents statutoryDamageCapCents regimeCapBreakable minI maxI
    rw [hAirReg, hAirWill]
    simp only [Bool.and_false, Bool.false_eq_true, ite_false, hKgAir, ite_true]
    have hPos : 0 ≤ vAir.claimedDamageCents := by omega
    simp only [hPos, ite_true]
    by_cases hLe : vAir.claimedDamageCents ≤ 3493 * vAir.damagedKg <;> simp [hLe] <;> omega
  · unfold multimodalDamagePenaltyCents regimeCapBreakable maxI
    rw [hRoadReg, hRoadWill]
    simp [hClaimRoad]

theorem thm17_montreal_2024_12_28_cutover_strict_increase
    (kg pkgs : Int) (hKgPos : 0 < kg) :
    statutoryDamageCapCents MultimodalRegime.MONTREAL_AIR_PRE_2024 kg pkgs <
      statutoryDamageCapCents MultimodalRegime.MONTREAL_AIR kg pkgs := by
  unfold statutoryDamageCapCents maxI
  have hNonneg : 0 ≤ kg := by omega
  simp [hNonneg]
  omega

theorem thm18_hague_visby_dual_weight_package_dominance
    (kg pkgs : Int) (hKg : 0 ≤ kg) (hPk : 0 ≤ pkgs) :
    269 * kg ≤ statutoryDamageCapCents MultimodalRegime.HAGUE_VISBY_MARITIME kg pkgs ∧
    89556 * pkgs ≤ statutoryDamageCapCents MultimodalRegime.HAGUE_VISBY_MARITIME kg pkgs := by
  unfold statutoryDamageCapCents maxI
  simp only [hKg, hPk, ite_true]
  by_cases hCmp : 269 * kg ≤ 89556 * pkgs <;> simp [hCmp] <;> omega

theorem thm19_multimodal_penalty_zero_when_compliant
    (v : MultimodalViolation) (escrowCents : Int)
    (hNoCollude : v.gammaBps < 5000)
    (hPermitOk  : v.commercialPermitValid = true)
    (hNoDamage  : v.claimedDamageCents ≤ 0)
    (hNoDelay   : v.slaDelayCents ≤ 0) :
    alpessMultimodalPenaltyCents v escrowCents = 0 := by
  have hCap := statutoryCap_nonneg v.regime v.damagedKg v.damagedPackages
  unfold alpessMultimodalPenaltyCents multimodalRawPenaltyCents
    multimodalCollusionPenaltyCents multimodalPermitPenaltyCents
    multimodalDamagePenaltyCents multimodalDelayPenaltyCents minI maxI
  have hNot5000 : ¬ (5000 ≤ v.gammaBps) := by omega
  simp only [hNot5000, ite_false, hPermitOk, ite_true]
  cases hw : v.willfulMisconduct && regimeCapBreakable v.regime <;>
  by_cases hc : 0 ≤ v.claimedDamageCents <;>
  by_cases hd : 0 ≤ v.slaDelayCents <;>
  by_cases hf : 0 ≤ v.contractedFreightCents <;>
  by_cases he : 0 ≤ escrowCents <;>
  simp [hc, hd, hf, he, hCap] <;> omega

theorem thm20_multimodal_penalty_nonneg_and_escrow_bounded
    (v : MultimodalViolation) (escrowCents : Int) (hEsc : 0 ≤ escrowCents) :
    0 ≤ alpessMultimodalPenaltyCents v escrowCents ∧
    alpessMultimodalPenaltyCents v escrowCents ≤ escrowCents := by
  have h1 := collusionPen_nonneg v
  have h2 := permitPen_nonneg v
  have h3 := damagePen_nonneg v
  have h4 := delayPen_nonneg v
  have hRaw : 0 ≤ multimodalRawPenaltyCents v := by
    unfold multimodalRawPenaltyCents; omega
  unfold alpessMultimodalPenaltyCents minI maxI
  simp only [hEsc, ite_true]
  by_cases hLe : multimodalRawPenaltyCents v ≤ escrowCents <;> simp [hLe] <;> omega

theorem thm21_multimodal_collusion_strictly_deterred
    (v : MultimodalViolation) (uTruthful illicitGain gainSlope escrowCents : Int)
    (hCol      : 5000 ≤ v.gammaBps)
    (hGain     : illicitGain ≤ (v.gammaBps - 4999) * gainSlope)
    (hSlopeDom : gainSlope ≤ v.collusionSlopeCents)
    (hGainPos  : 0 ≤ gainSlope)
    (hBondPos  : 0 < v.forfeitedBondCents)
    (hEscCover : multimodalRawPenaltyCents v ≤ escrowCents) :
    uTruthful + illicitGain - alpessMultimodalPenaltyCents v escrowCents < uTruthful := by
  have hSlopeNonneg : 0 ≤ v.collusionSlopeCents := by omega
  have hProdLe : (v.gammaBps - 4999) * gainSlope ≤ (v.gammaBps - 4999) * v.collusionSlopeCents := by
    have hDiff : 0 ≤ (v.gammaBps - 4999) * (v.collusionSlopeCents - gainSlope) :=
      Int.mul_nonneg (by omega) (by omega)
    have hSub : (v.gammaBps - 4999) * (v.collusionSlopeCents - gainSlope) =
        (v.gammaBps - 4999) * v.collusionSlopeCents - (v.gammaBps - 4999) * gainSlope := by
      rw [Int.mul_sub]
    omega
  have hColGt : illicitGain < multimodalCollusionPenaltyCents v := by
    unfold multimodalCollusionPenaltyCents maxI
    simp only [hCol, hSlopeNonneg, show 0 ≤ v.forfeitedBondCents by omega, ite_true]
    omega
  have hP := permitPen_nonneg v
  have hDm := damagePen_nonneg v
  have hDl := delayPen_nonneg v
  have hC := collusionPen_nonneg v
  have hRawGt : illicitGain < multimodalRawPenaltyCents v := by
    unfold multimodalRawPenaltyCents; omega
  have hEscNonneg : 0 ≤ escrowCents := by
    unfold multimodalRawPenaltyCents at hEscCover; omega
  have hEq : alpessMultimodalPenaltyCents v escrowCents = multimodalRawPenaltyCents v := by
    unfold alpessMultimodalPenaltyCents minI maxI
    simp [hEscNonneg, hEscCover]
  omega

theorem escrow_split_bounds (slashed escrowCents auditFeeBps : Int)
    (hS0 : 0 ≤ slashed) (hSE : slashed ≤ escrowCents)
    (hF0 : 0 ≤ auditFeeBps) (hF1 : auditFeeBps ≤ 10000) :
    0 ≤ escrowCents - slashed ∧
    0 ≤ slashed - (slashed * auditFeeBps) / 10000 ∧
    0 ≤ (slashed * auditFeeBps) / 10000 ∧
    (escrowCents - slashed) + (slashed - (slashed * auditFeeBps) / 10000) +
      (slashed * auditFeeBps) / 10000 = escrowCents := by
  have hMulLo : 0 ≤ slashed * auditFeeBps := Int.mul_nonneg hS0 hF0
  have hMulHi : slashed * auditFeeBps ≤ slashed * 10000 := by
    have hDiff : 0 ≤ slashed * (10000 - auditFeeBps) := Int.mul_nonneg hS0 (by omega)
    have hSub : slashed * (10000 - auditFeeBps) = slashed * 10000 - slashed * auditFeeBps := by
      rw [Int.mul_sub]
    omega
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem thm22_multimodal_escrow_three_way_cent_conservation
    (v : MultimodalViolation) (escrowCents auditFeeBps : Int)
    (hEsc : 0 ≤ escrowCents)
    (hFeeLo : 0 ≤ auditFeeBps) (hFeeHi : auditFeeBps ≤ 10000) :
    let slashed := alpessMultimodalPenaltyCents v escrowCents
    let protocolFee := (slashed * auditFeeBps) / 10000
    let shipperRestitution := slashed - protocolFee
    let carrierNet := escrowCents - slashed
    0 ≤ carrierNet ∧ 0 ≤ shipperRestitution ∧ 0 ≤ protocolFee ∧
    carrierNet + shipperRestitution + protocolFee = escrowCents := by
  have hBounds := thm20_multimodal_penalty_nonneg_and_escrow_bounded v escrowCents hEsc
  exact escrow_split_bounds (alpessMultimodalPenaltyCents v escrowCents) escrowCents auditFeeBps
    hBounds.1 hBounds.2 hFeeLo hFeeHi

end AlpessVaiegFarukiE8CD36

#print axioms AlpessVaiegFarukiE8CD36.thm01_vaieg_supply_and_merkle_sound
#print axioms AlpessVaiegFarukiE8CD36.thm02_rfc6962_merkle_append_subtree_consistency
#print axioms AlpessVaiegFarukiE8CD36.thm03_edge_guard_blocks_malleable_k2k3_and_replay
#print axioms AlpessVaiegFarukiE8CD36.thm04_che_4d_quasilinear_scoring_vcg_joint_dsic
#print axioms AlpessVaiegFarukiE8CD36.thm05_che_4d_scoring_vcg_individual_rationality
#print axioms AlpessVaiegFarukiE8CD36.thm06_zhao_p10_entangled_externality_breaks_naive_vcg
#print axioms AlpessVaiegFarukiE8CD36.thm07_kraus_convex_simplex_conservation
#print axioms AlpessVaiegFarukiE8CD36.thm08_zenodo_table2_weights_strictly_positive_simplex
#print axioms AlpessVaiegFarukiE8CD36.thm09_omega_che_score_wdp_optimality
#print axioms AlpessVaiegFarukiE8CD36.thm10_decoherent_che_score_reduces_to_reverse_vcg
#print axioms AlpessVaiegFarukiE8CD36.thm11_omega_b3_universal_step_recurrence
#print axioms AlpessVaiegFarukiE8CD36.thm12_omega_b3_dp_closed_finite_decide
#print axioms AlpessVaiegFarukiE8CD36.thm13_chrono_key_collision_at_10000_and_injective_at_10001
#print axioms AlpessVaiegFarukiE8CD36.thm14_chrono_bitemporal_cutover_evicts_stale_window
#print axioms AlpessVaiegFarukiE8CD36.thm15_chrono_quantization_within_half_cent_and_zero_memo_drift
#print axioms AlpessVaiegFarukiE8CD36.thm16_montreal_unbreakable_vs_cmr_willful_breakability
#print axioms AlpessVaiegFarukiE8CD36.thm17_montreal_2024_12_28_cutover_strict_increase
#print axioms AlpessVaiegFarukiE8CD36.thm18_hague_visby_dual_weight_package_dominance
#print axioms AlpessVaiegFarukiE8CD36.thm19_multimodal_penalty_zero_when_compliant
#print axioms AlpessVaiegFarukiE8CD36.thm20_multimodal_penalty_nonneg_and_escrow_bounded
#print axioms AlpessVaiegFarukiE8CD36.thm21_multimodal_collusion_strictly_deterred
#print axioms AlpessVaiegFarukiE8CD36.thm22_multimodal_escrow_three_way_cent_conservation
