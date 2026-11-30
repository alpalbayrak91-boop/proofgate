/-!
# ProofGate Sakaguchi-Kuramoto Frustrated Phase-Drift Guard Soundness (IS-K10-SAKAGUCHI-LEAN-01)

Pure Lean 4.36.0 Init formalization (0 imports, 0 sorry, 0 admit, 0 custom axiom,
0 native_decide, 0 Lean.ofReduceBool, 0 unused variables, 0 chr(36) / KURAL-3 compliant).

Work Item: IS-AHORTAZ-0112E5 / IS-K10-SAKAGUCHI-LEAN-01
Extends: BLG-5CF75801 (`formal/ProofGateKuramotoSpecGateSoundness.lean`)
Topic: KONU-10-DISIPLINLERARASI-BILIM x ProofGate

Formalizes:
1. Two-round integer-lattice Sakaguchi-Kuramoto (1986) phase-drift predicate
   `hasFrustratedPhaseDrift` using exact integer dot-product (`c0*c1 + s0*s1 <= 0`)
   and cross-product (`(c0*s1 - s0*c1)^2 * M^2 > maxSinBps^2 * (c0^2+s0^2) * (c1^2+s1^2)`)
   with zero floating-point arithmetic or trigonometric calls.
2. Exact 2D Brahmagupta-Fibonacci / Lagrange rotation-sine identity:
   `(c0^2 + s0^2) * (c1^2 + s1^2) = (c0*c1 + s0*s1)^2 + (c0*s1 - s0*c1)^2`.
3. Two-round frustration-aware ProofGate operator `sakaguchiKuramotoDriftGuard`
   and score `sakaguchiKuramotoDriftScoreBps` (`holdFrustratedDrift = -21200 bps`).
4. Soundness of `acceptCertified`, hemisphere-reversal rejection (`dot <= 0`),
   zero-drift reflexive stability (`prev = curr`), non-compensatory G1/G2/SingleFamily
   dominance, and `31197 bps >= 28425 bps` separation between drift-holds and certified accepts.
-/

namespace AlpLab.ProofGate.SakaguchiDriftGuard

def scaleM : Int := 10000
def scaleMSq : Int := 100000000
def acceptRBps : Int := 8500
def alignCosBps : Int := 8000
def holdRBps : Int := 6000
def maxDriftSinBps : Int := 1500

structure JudgeVote where
  familyId : Nat
  cosBps   : Int
  sinBps   : Int
  deriving DecidableEq, Repr

abbrev validPhasorProp (v : JudgeVote) : Prop :=
  v.cosBps * v.cosBps + v.sinBps * v.sinBps ≤ scaleMSq

def validPhasor (v : JudgeVote) : Bool :=
  decide (v.cosBps * v.cosBps + v.sinBps * v.sinBps ≤ scaleMSq)

def AllValidPhasorsProp : List JudgeVote → Prop
  | [] => True
  | v :: vs => validPhasorProp v ∧ AllValidPhasorsProp vs

def allValidPhasors : List JudgeVote → Bool
  | [] => true
  | v :: vs => validPhasor v && allValidPhasors vs

def sumCos : List JudgeVote → Int
  | [] => 0
  | v :: vs => v.cosBps + sumCos vs

def sumSin : List JudgeVote → Int
  | [] => 0
  | v :: vs => v.sinBps + sumSin vs

def orderParamNum (votes : List JudgeVote) : Int :=
  sumCos votes * sumCos votes + sumSin votes * sumSin votes

def meetsCoherenceBps (votes : List JudgeVote) (tauBps : Int) : Bool :=
  let n : Int := (votes.length : Int)
  decide (0 < n ∧ n * n * (tauBps * tauBps) ≤ orderParamNum votes)

def meetsPositiveAlignBps (votes : List JudgeVote) (tauBps : Int) : Bool :=
  let n : Int := (votes.length : Int)
  decide (0 < n ∧ n * tauBps ≤ sumCos votes)

def isAntipodalSyncBps (votes : List JudgeVote) (tauBps : Int) : Bool :=
  let n : Int := (votes.length : Int)
  decide (0 < n ∧ sumCos votes ≤ -(n * tauBps))

def natInList (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => (x == y) || natInList x ys

def distinctFamiliesList : List JudgeVote → List Nat
  | [] => []
  | v :: vs =>
    if natInList v.familyId (distinctFamiliesList vs) then
      distinctFamiliesList vs
    else
      v.familyId :: distinctFamiliesList vs

def distinctFamilyCount (votes : List JudgeVote) : Nat :=
  (distinctFamiliesList votes).length

def hasSingleFamilyVeto (votes : List JudgeVote) : Bool :=
  decide (distinctFamilyCount votes < 2)

inductive SakaguchiGateVerdict where
  | invalidDomain
  | rejectG1Ast
  | rejectG2Lean
  | vetoSingleFamily
  | rejectSyncOpposition
  | holdPhaseDivergence
  | holdFrustratedDrift
  | holdPhaseUncertainty
  | acceptCertified
  deriving DecidableEq, Repr

def kuramotoBaseGate (g1AstPass g2LeanPass : Bool) (votes : List JudgeVote) : SakaguchiGateVerdict :=
  if votes.isEmpty || !(allValidPhasors votes) then
    SakaguchiGateVerdict.invalidDomain
  else if !g1AstPass then
    SakaguchiGateVerdict.rejectG1Ast
  else if !g2LeanPass then
    SakaguchiGateVerdict.rejectG2Lean
  else if hasSingleFamilyVeto votes then
    SakaguchiGateVerdict.vetoSingleFamily
  else if meetsCoherenceBps votes acceptRBps && isAntipodalSyncBps votes alignCosBps then
    SakaguchiGateVerdict.rejectSyncOpposition
  else if !(meetsCoherenceBps votes holdRBps) then
    SakaguchiGateVerdict.holdPhaseDivergence
  else if meetsCoherenceBps votes acceptRBps && meetsPositiveAlignBps votes alignCosBps then
    SakaguchiGateVerdict.acceptCertified
  else
    SakaguchiGateVerdict.holdPhaseUncertainty

def phasorDot (prevVotes currVotes : List JudgeVote) : Int :=
  sumCos prevVotes * sumCos currVotes + sumSin prevVotes * sumSin currVotes

def phasorCross (prevVotes currVotes : List JudgeVote) : Int :=
  sumCos prevVotes * sumSin currVotes - sumSin prevVotes * sumCos currVotes

def hasFrustratedPhaseDrift
    (prevVotes currVotes : List JudgeVote)
    (maxSinBps : Int := maxDriftSinBps) : Bool :=
  if prevVotes.isEmpty || currVotes.isEmpty then
    true
  else
    let n0Sq : Int := orderParamNum prevVotes
    let n1Sq : Int := orderParamNum currVotes
    let dot  : Int := phasorDot prevVotes currVotes
    let cr   : Int := phasorCross prevVotes currVotes
    decide (n0Sq ≤ 0 ∨ n1Sq ≤ 0 ∨ dot ≤ 0 ∨
      (maxSinBps * maxSinBps) * n0Sq * n1Sq < (cr * cr) * scaleMSq)

def sakaguchiKuramotoDriftGuard
    (g1AstPass g2LeanPass : Bool)
    (prevVotes currVotes : List JudgeVote)
    (maxSinBps : Int := maxDriftSinBps) : SakaguchiGateVerdict :=
  if prevVotes.isEmpty || !(allValidPhasors prevVotes) ||
     currVotes.isEmpty || !(allValidPhasors currVotes) then
    SakaguchiGateVerdict.invalidDomain
  else if !g1AstPass then
    SakaguchiGateVerdict.rejectG1Ast
  else if !g2LeanPass then
    SakaguchiGateVerdict.rejectG2Lean
  else if hasSingleFamilyVeto currVotes then
    SakaguchiGateVerdict.vetoSingleFamily
  else if meetsCoherenceBps currVotes acceptRBps && isAntipodalSyncBps currVotes alignCosBps then
    SakaguchiGateVerdict.rejectSyncOpposition
  else if !(meetsCoherenceBps currVotes holdRBps) then
    SakaguchiGateVerdict.holdPhaseDivergence
  else if meetsCoherenceBps currVotes acceptRBps && meetsPositiveAlignBps currVotes alignCosBps then
    if hasFrustratedPhaseDrift prevVotes currVotes maxSinBps then
      SakaguchiGateVerdict.holdFrustratedDrift
    else
      SakaguchiGateVerdict.acceptCertified
  else
    SakaguchiGateVerdict.holdPhaseUncertainty

def rSquaredBps (votes : List JudgeVote) : Int :=
  if (votes.length : Int) ≤ 0 then 0
  else orderParamNum votes / ((votes.length : Int) * (votes.length : Int) * scaleM)

def sakaguchiKuramotoDriftScoreBps
    (g1AstPass g2LeanPass : Bool)
    (prevVotes currVotes : List JudgeVote)
    (maxSinBps : Int := maxDriftSinBps) : Int :=
  match sakaguchiKuramotoDriftGuard g1AstPass g2LeanPass prevVotes currVotes maxSinBps with
  | SakaguchiGateVerdict.invalidDomain        => -26000
  | SakaguchiGateVerdict.rejectG1Ast          => -25000
  | SakaguchiGateVerdict.rejectG2Lean         => -24500
  | SakaguchiGateVerdict.vetoSingleFamily     => -23000
  | SakaguchiGateVerdict.rejectSyncOpposition => -22000
  | SakaguchiGateVerdict.holdPhaseDivergence  => -21500
  | SakaguchiGateVerdict.holdFrustratedDrift  => -21200
  | SakaguchiGateVerdict.holdPhaseUncertainty => -21000
  | SakaguchiGateVerdict.acceptCertified      => rSquaredBps currVotes

theorem skd_t01_brahmagupta_fibonacci_rotation_identity (c0 s0 c1 s1 : Int) :
    (c0 * c1 + s0 * s1) * (c0 * c1 + s0 * s1) +
    (c0 * s1 - s0 * c1) * (c0 * s1 - s0 * c1) =
    (c0 * c0 + s0 * s0) * (c1 * c1 + s1 * s1) := by
  have h1 : (c0 * c1 + s0 * s1) * (c0 * c1 + s0 * s1) =
            c0 * c0 * (c1 * c1) + 2 * (c0 * s0 * c1 * s1) + s0 * s0 * (s1 * s1) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have ha1 : c0 * c1 * (c0 * c1) = c0 * c0 * (c1 * c1) := by
      calc c0 * c1 * (c0 * c1) = c0 * (c1 * (c0 * c1)) := Int.mul_assoc c0 c1 (c0 * c1)
        _ = c0 * (c0 * c1 * c1) := by rw [Int.mul_comm c1 (c0 * c1)]
        _ = c0 * (c0 * (c1 * c1)) := by rw [Int.mul_assoc c0 c1 c1]
        _ = c0 * c0 * (c1 * c1) := (Int.mul_assoc c0 c0 (c1 * c1)).symm
    have ha2 : s0 * s1 * (s0 * s1) = s0 * s0 * (s1 * s1) := by
      calc s0 * s1 * (s0 * s1) = s0 * (s1 * (s0 * s1)) := Int.mul_assoc s0 s1 (s0 * s1)
        _ = s0 * (s0 * s1 * s1) := by rw [Int.mul_comm s1 (s0 * s1)]
        _ = s0 * (s0 * (s1 * s1)) := by rw [Int.mul_assoc s0 s1 s1]
        _ = s0 * s0 * (s1 * s1) := (Int.mul_assoc s0 s0 (s1 * s1)).symm
    have ha3 : c0 * c1 * (s0 * s1) = c0 * s0 * c1 * s1 := by
      calc c0 * c1 * (s0 * s1) = c0 * (c1 * (s0 * s1)) := Int.mul_assoc c0 c1 (s0 * s1)
        _ = c0 * (s0 * s1 * c1) := by rw [Int.mul_comm c1 (s0 * s1)]
        _ = c0 * (s0 * (s1 * c1)) := by rw [Int.mul_assoc s0 s1 c1]
        _ = c0 * (s0 * (c1 * s1)) := by rw [Int.mul_comm s1 c1]
        _ = c0 * s0 * (c1 * s1) := (Int.mul_assoc c0 s0 (c1 * s1)).symm
        _ = c0 * s0 * c1 * s1 := (Int.mul_assoc (c0 * s0) c1 s1).symm
    have ha4 : s0 * s1 * (c0 * c1) = c0 * s0 * c1 * s1 := by
      rw [Int.mul_comm (s0 * s1) (c0 * c1)]
      exact ha3
    rw [ha1, ha2, ha3, ha4]
    omega
  have h2 : (c0 * s1 - s0 * c1) * (c0 * s1 - s0 * c1) =
            c0 * c0 * (s1 * s1) - 2 * (c0 * s0 * c1 * s1) + s0 * s0 * (c1 * c1) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hb1 : c0 * s1 * (c0 * s1) = c0 * c0 * (s1 * s1) := by
      calc c0 * s1 * (c0 * s1) = c0 * (s1 * (c0 * s1)) := Int.mul_assoc c0 s1 (c0 * s1)
        _ = c0 * (c0 * s1 * s1) := by rw [Int.mul_comm s1 (c0 * s1)]
        _ = c0 * (c0 * (s1 * s1)) := by rw [Int.mul_assoc c0 s1 s1]
        _ = c0 * c0 * (s1 * s1) := (Int.mul_assoc c0 c0 (s1 * s1)).symm
    have hb2 : s0 * c1 * (s0 * c1) = s0 * s0 * (c1 * c1) := by
      calc s0 * c1 * (s0 * c1) = s0 * (c1 * (s0 * c1)) := Int.mul_assoc s0 c1 (s0 * c1)
        _ = s0 * (s0 * c1 * c1) := by rw [Int.mul_comm c1 (s0 * c1)]
        _ = s0 * (s0 * (c1 * c1)) := by rw [Int.mul_assoc s0 c1 c1]
        _ = s0 * s0 * (c1 * c1) := (Int.mul_assoc s0 s0 (c1 * c1)).symm
    have hb3 : c0 * s1 * (s0 * c1) = c0 * s0 * c1 * s1 := by
      calc c0 * s1 * (s0 * c1) = c0 * (s1 * (s0 * c1)) := Int.mul_assoc c0 s1 (s0 * c1)
        _ = c0 * (s0 * c1 * s1) := by rw [Int.mul_comm s1 (s0 * c1)]
        _ = c0 * s0 * c1 * s1 := by rw [← Int.mul_assoc c0 (s0 * c1) s1, ← Int.mul_assoc c0 s0 c1]
    have hb4 : s0 * c1 * (c0 * s1) = c0 * s0 * c1 * s1 := by
      rw [Int.mul_comm (s0 * c1) (c0 * s1)]
      exact hb3
    rw [hb1, hb2, hb3, hb4]
    omega
  have h3 : (c0 * c0 + s0 * s0) * (c1 * c1 + s1 * s1) =
            c0 * c0 * (c1 * c1) + c0 * c0 * (s1 * s1) + s0 * s0 * (c1 * c1) + s0 * s0 * (s1 * s1) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  omega

theorem skd_t02_reflexive_zero_cross (votes : List JudgeVote) :
    phasorCross votes votes = 0 := by
  unfold phasorCross
  rw [Int.mul_comm (sumSin votes) (sumCos votes)]
  omega

theorem skd_t03_identical_rounds_zero_drift (v : JudgeVote) (vs : List JudgeVote)
    (maxSinBps : Int)
    (hpos : 0 < orderParamNum (v :: vs))
    (hnn : 0 ≤ (maxSinBps * maxSinBps) * orderParamNum (v :: vs) * orderParamNum (v :: vs)) :
    hasFrustratedPhaseDrift (v :: vs) (v :: vs) maxSinBps = false := by
  unfold hasFrustratedPhaseDrift
  simp only [List.isEmpty, Bool.or_self]
  have hdot : phasorDot (v :: vs) (v :: vs) = orderParamNum (v :: vs) := rfl
  have hcr : phasorCross (v :: vs) (v :: vs) = 0 := skd_t02_reflexive_zero_cross (v :: vs)
  rw [hdot, hcr]
  simp only [Int.mul_zero, Int.zero_mul]
  exact decide_eq_false (by omega)

theorem skd_t04_hemisphere_reversal_triggers_drift
    (prevVotes currVotes : List JudgeVote) (maxSinBps : Int)
    (hdot : phasorDot prevVotes currVotes ≤ 0) :
    hasFrustratedPhaseDrift prevVotes currVotes maxSinBps = true := by
  unfold hasFrustratedPhaseDrift
  split
  · rfl
  · exact decide_eq_true (Or.inr (Or.inr (Or.inl hdot)))

theorem skd_t05_empty_prev_fails_closed
    (g1 g2 : Bool) (currVotes : List JudgeVote) (maxSinBps : Int) :
    sakaguchiKuramotoDriftGuard g1 g2 [] currVotes maxSinBps = SakaguchiGateVerdict.invalidDomain ∧
    sakaguchiKuramotoDriftScoreBps g1 g2 [] currVotes maxSinBps = -26000 := by
  unfold sakaguchiKuramotoDriftScoreBps sakaguchiKuramotoDriftGuard
  simp [List.isEmpty]

theorem skd_t06_g1_g2_dominance
    (g1 g2 : Bool) (prevVotes currVotes : List JudgeVote) (maxSinBps : Int)
    (hfail : g1 = false ∨ g2 = false) :
    sakaguchiKuramotoDriftGuard g1 g2 prevVotes currVotes maxSinBps ≠
      SakaguchiGateVerdict.acceptCertified ∧
    sakaguchiKuramotoDriftScoreBps g1 g2 prevVotes currVotes maxSinBps ≤ -24500 := by
  cases hfail with
  | inl hg1 =>
    rw [hg1]
    unfold sakaguchiKuramotoDriftScoreBps sakaguchiKuramotoDriftGuard
    split
    · simp
    · simp
  | inr hg2 =>
    rw [hg2]
    unfold sakaguchiKuramotoDriftScoreBps sakaguchiKuramotoDriftGuard
    split
    · simp
    · split
      · simp
      · simp

theorem skd_t07_drift_downgrades_accept_to_hold
    (g1 g2 : Bool) (prevVotes currVotes : List JudgeVote) (maxSinBps : Int)
    (hdom : (prevVotes.isEmpty || !(allValidPhasors prevVotes) ||
             currVotes.isEmpty || !(allValidPhasors currVotes)) = false)
    (hg1 : g1 = true) (hg2 : g2 = true)
    (hveto : hasSingleFamilyVeto currVotes = false)
    (hanti : (meetsCoherenceBps currVotes acceptRBps && isAntipodalSyncBps currVotes alignCosBps) = false)
    (hhold : meetsCoherenceBps currVotes holdRBps = true)
    (hacc : (meetsCoherenceBps currVotes acceptRBps && meetsPositiveAlignBps currVotes alignCosBps) = true)
    (hdrift : hasFrustratedPhaseDrift prevVotes currVotes maxSinBps = true) :
    sakaguchiKuramotoDriftGuard g1 g2 prevVotes currVotes maxSinBps =
      SakaguchiGateVerdict.holdFrustratedDrift ∧
    sakaguchiKuramotoDriftScoreBps g1 g2 prevVotes currVotes maxSinBps = -21200 := by
  unfold sakaguchiKuramotoDriftScoreBps sakaguchiKuramotoDriftGuard
  rw [hdom, hg1, hg2, hveto, hanti, hhold, hacc, hdrift]
  simp

theorem skd_t08_two_round_accept_soundness
    (g1 g2 : Bool) (prevVotes currVotes : List JudgeVote) (maxSinBps : Int)
    (hacc : sakaguchiKuramotoDriftGuard g1 g2 prevVotes currVotes maxSinBps =
      SakaguchiGateVerdict.acceptCertified) :
    g1 = true ∧
    g2 = true ∧
    hasSingleFamilyVeto currVotes = false ∧
    hasFrustratedPhaseDrift prevVotes currVotes maxSinBps = false ∧
    0 < phasorDot prevVotes currVotes ∧
    (phasorCross prevVotes currVotes * phasorCross prevVotes currVotes) * scaleMSq ≤
      (maxSinBps * maxSinBps) * orderParamNum prevVotes * orderParamNum currVotes := by
  unfold sakaguchiKuramotoDriftGuard at hacc
  split at hacc
  · cases hacc
  · rename_i hdom
    have hprevNotEmpty : prevVotes.isEmpty = false := by
      cases he : prevVotes.isEmpty with
      | false => rfl
      | true => simp [he] at hdom
    have hcurrNotEmpty : currVotes.isEmpty = false := by
      cases he : currVotes.isEmpty with
      | false => rfl
      | true => simp [he] at hdom
    split at hacc
    · cases hacc
    · rename_i hg1n
      have hg1 : g1 = true := by cases g1 <;> simp_all
      split at hacc
      · cases hacc
      · rename_i hg2n
        have hg2 : g2 = true := by cases g2 <;> simp_all
        split at hacc
        · cases hacc
        · rename_i hveton
          have hveto : hasSingleFamilyVeto currVotes = false := by
            cases hv : hasSingleFamilyVeto currVotes <;> simp_all
          split at hacc
          · cases hacc
          · split at hacc
            · cases hacc
            · split at hacc
              · split at hacc
                · cases hacc
                · rename_i hnodrift
                  have hd : hasFrustratedPhaseDrift prevVotes currVotes maxSinBps = false := by
                    cases hdf : hasFrustratedPhaseDrift prevVotes currVotes maxSinBps <;> simp_all
                  have hdUnfold := hd
                  unfold hasFrustratedPhaseDrift at hdUnfold
                  rw [hprevNotEmpty, hcurrNotEmpty] at hdUnfold
                  simp only [Bool.or_self] at hdUnfold
                  have hnotOr := of_decide_eq_false hdUnfold
                  refine ⟨hg1, hg2, hveto, hd, ?_, ?_⟩
                  · omega
                  · omega
              · cases hacc

theorem skd_t09_canonical_stable_rotation_passes :
    let v0 : List JudgeVote := [⟨1, 9998, -199⟩, ⟨2, 10000, 0⟩, ⟨3, 9998, 199⟩]
    let vSmall : List JudgeVote := [⟨1, 9982, 599⟩, ⟨2, 9968, 799⟩, ⟨3, 9950, 998⟩]
    sakaguchiKuramotoDriftGuard true true v0 vSmall maxDriftSinBps =
      SakaguchiGateVerdict.acceptCertified ∧
    sakaguchiKuramotoDriftScoreBps true true v0 vSmall maxDriftSinBps = 9997 := by
  decide

theorem skd_t10_canonical_frustrated_drift_caught :
    let v0 : List JudgeVote := [⟨1, 9998, -199⟩, ⟨2, 10000, 0⟩, ⟨3, 9998, 199⟩]
    let vDrift : List JudgeVote := [⟨1, 9637, -2667⟩, ⟨2, 9689, -2474⟩, ⟨3, 9736, -2279⟩]
    kuramotoBaseGate true true vDrift = SakaguchiGateVerdict.acceptCertified ∧
    sakaguchiKuramotoDriftGuard true true v0 vDrift maxDriftSinBps =
      SakaguchiGateVerdict.holdFrustratedDrift ∧
    sakaguchiKuramotoDriftScoreBps true true v0 vDrift maxDriftSinBps = -21200 := by
  decide

theorem skd_t11_single_family_clone_vetoed_under_zero_drift :
    let vClone : List JudgeVote := [⟨1, 10000, 0⟩, ⟨1, 10000, 0⟩, ⟨1, 10000, 0⟩]
    hasFrustratedPhaseDrift vClone vClone maxDriftSinBps = false ∧
    sakaguchiKuramotoDriftGuard true true vClone vClone maxDriftSinBps =
      SakaguchiGateVerdict.vetoSingleFamily ∧
    sakaguchiKuramotoDriftScoreBps true true vClone vClone maxDriftSinBps = -23000 := by
  decide

theorem skd_t12_frustrated_drift_score_gap_witness :
    let v0 : List JudgeVote := [⟨1, 9998, -199⟩, ⟨2, 10000, 0⟩, ⟨3, 9998, 199⟩]
    let vSmall : List JudgeVote := [⟨1, 9982, 599⟩, ⟨2, 9968, 799⟩, ⟨3, 9950, 998⟩]
    let vDrift : List JudgeVote := [⟨1, 9637, -2667⟩, ⟨2, 9689, -2474⟩, ⟨3, 9736, -2279⟩]
    sakaguchiKuramotoDriftScoreBps true true v0 vSmall maxDriftSinBps -
      sakaguchiKuramotoDriftScoreBps true true v0 vDrift maxDriftSinBps = 31197 := by
  decide

#print axioms skd_t01_brahmagupta_fibonacci_rotation_identity
#print axioms skd_t02_reflexive_zero_cross
#print axioms skd_t03_identical_rounds_zero_drift
#print axioms skd_t04_hemisphere_reversal_triggers_drift
#print axioms skd_t05_empty_prev_fails_closed
#print axioms skd_t06_g1_g2_dominance
#print axioms skd_t07_drift_downgrades_accept_to_hold
#print axioms skd_t08_two_round_accept_soundness
#print axioms skd_t09_canonical_stable_rotation_passes
#print axioms skd_t10_canonical_frustrated_drift_caught
#print axioms skd_t11_single_family_clone_vetoed_under_zero_drift
#print axioms skd_t12_frustrated_drift_score_gap_witness

end AlpLab.ProofGate.SakaguchiDriftGuard
