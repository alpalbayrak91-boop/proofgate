-- SPDX-License-Identifier: MIT
/-!
ProofGate G96 Formal Soundness (Pure-Init Lean 4, zero external imports).
Covers:
1. ProofVMM 5-tier maturity lattice (L0..L4), Compile-Faithfulness Gap Delta = L_tech - L_cred,
   conservation L_cred + Delta = L_tech, and weakest-link DAG propagation properties.
2. Schiller Recursor-Elimination separation: kernel validity does not imply recursor elimination,
   and transport-only certificates induce positive Compile-Faithfulness Gap (Delta = 2).
3. Discrete bps Bures-Wasserstein energy decomposition: E_spec + E_org = d_BW^2,
   pinching inequality E_spec <= d_BW^2 -> E_org >= 0, and commuting zero-org case.
4. Unified G96 fail-closed gate soundness.
-/

namespace ProofGateG96

/-- ProofVMM maturity tier (0..4) for a proof node. -/
structure VmmState where
  lTech : Nat
  lCred : Nat
  hTechBound : lTech ≤ 4
  hCredLeTech : lCred ≤ lTech

/-- Compile-Faithfulness Gap Delta = L_tech - L_cred (Mickus & Petkevicius, 2026). -/
def compileFaithfulnessGap (s : VmmState) : Nat :=
  s.lTech - s.lCred

theorem gap_conservation (s : VmmState) :
    s.lCred + compileFaithfulnessGap s = s.lTech := by
  unfold compileFaithfulnessGap
  have h := s.hCredLeTech
  omega

theorem gap_le_four (s : VmmState) :
    compileFaithfulnessGap s ≤ 4 := by
  unfold compileFaithfulnessGap
  have h1 := s.hTechBound
  omega

theorem zero_gap_iff_equal (s : VmmState) :
    compileFaithfulnessGap s = 0 ↔ s.lCred = s.lTech := by
  unfold compileFaithfulnessGap
  have h := s.hCredLeTech
  omega

/-- Weakest-link DAG maturity propagation operator. -/
def propagateStep (localM depM : VmmState) : VmmState where
  lTech := if localM.lTech ≤ depM.lTech then localM.lTech else depM.lTech
  lCred := if localM.lCred ≤ depM.lCred then localM.lCred else depM.lCred
  hTechBound := by
    have h1 := localM.hTechBound
    have h2 := depM.hTechBound
    split <;> omega
  hCredLeTech := by
    have h1 := localM.hCredLeTech
    have h2 := depM.hCredLeTech
    split <;> split <;> omega

theorem propagate_tech_le_local (a b : VmmState) :
    (propagateStep a b).lTech ≤ a.lTech := by
  simp only [propagateStep]
  split <;> omega

theorem propagate_tech_le_dep (a b : VmmState) :
    (propagateStep a b).lTech ≤ b.lTech := by
  simp only [propagateStep]
  split <;> omega

theorem propagate_cred_le_local (a b : VmmState) :
    (propagateStep a b).lCred ≤ a.lCred := by
  simp only [propagateStep]
  split <;> omega

theorem propagate_cred_le_dep (a b : VmmState) :
    (propagateStep a b).lCred ≤ b.lCred := by
  simp only [propagateStep]
  split <;> omega

theorem propagate_idempotent_tech (a : VmmState) :
    (propagateStep a a).lTech = a.lTech := by
  simp only [propagateStep]
  split <;> omega

theorem propagate_idempotent_cred (a : VmmState) :
    (propagateStep a a).lCred = a.lCred := by
  simp only [propagateStep]
  split <;> omega

theorem propagate_gap_upper_bound (a b : VmmState) :
    compileFaithfulnessGap (propagateStep a b) ≤
      if compileFaithfulnessGap a ≤ compileFaithfulnessGap b then
        compileFaithfulnessGap b
      else compileFaithfulnessGap a := by
  unfold compileFaithfulnessGap propagateStep
  simp only
  have ha := a.hCredLeTech
  have hb := b.hCredLeTech
  split <;> split <;> split <;> omega

/-- Ring 2: Recursor-elimination vs transport-only audit model (Schiller, 2026). -/
structure RecursorAudit where
  kernelValid : Bool
  recursorEliminated : Bool
  trivialPredReached : Bool

def inferredLTech (r : RecursorAudit) : Nat :=
  if r.kernelValid then 3 else 0

def inferredLCred (r : RecursorAudit) : Nat :=
  if !r.kernelValid then 0
  else if (!r.recursorEliminated) || r.trivialPredReached then 1
  else 3

def inferredRecGap (r : RecursorAudit) : Nat :=
  inferredLTech r - inferredLCred r

theorem recursor_cred_le_tech (r : RecursorAudit) :
    inferredLCred r ≤ inferredLTech r := by
  cases hv : r.kernelValid <;> cases hr : r.recursorEliminated <;> cases ht : r.trivialPredReached <;>
    simp [inferredLTech, inferredLCred, hv, hr, ht]

theorem transport_only_positive_gap (r : RecursorAudit)
    (hv : r.kernelValid = true)
    (hno : r.recursorEliminated = false) :
    inferredRecGap r = 2 := by
  simp [inferredRecGap, inferredLTech, inferredLCred, hv, hno]

theorem trivial_pred_positive_gap (r : RecursorAudit)
    (hv : r.kernelValid = true)
    (ht : r.trivialPredReached = true) :
    inferredRecGap r = 2 := by
  cases hr : r.recursorEliminated <;>
    simp [inferredRecGap, inferredLTech, inferredLCred, hv, hr, ht]

theorem full_eliminated_zero_gap (r : RecursorAudit)
    (hv : r.kernelValid = true)
    (hr : r.recursorEliminated = true)
    (ht : r.trivialPredReached = false) :
    inferredRecGap r = 0 := by
  simp [inferredRecGap, inferredLTech, inferredLCred, hv, hr, ht]

/-- Ring 3: Discrete bps Bures-Wasserstein decomposition (Yi & Wang, 2026).
    All energies scaled in non-negative integer bps (1.0 = 10000 bps).
-/
structure BwEnergyBps where
  bwSqBps : Nat
  eSpecBps : Nat
  hPinch : eSpecBps ≤ bwSqBps

def eOrgBps (b : BwEnergyBps) : Nat :=
  b.bwSqBps - b.eSpecBps

theorem bw_energy_conservation (b : BwEnergyBps) :
    b.eSpecBps + eOrgBps b = b.bwSqBps := by
  unfold eOrgBps
  have h := b.hPinch
  omega

theorem bw_commuting_zero_org (b : BwEnergyBps)
    (hComm : b.eSpecBps = b.bwSqBps) :
    eOrgBps b = 0 := by
  unfold eOrgBps
  omega

theorem bw_strict_pinch_positive_org (b : BwEnergyBps)
    (hStrict : b.eSpecBps < b.bwSqBps) :
    0 < eOrgBps b := by
  unfold eOrgBps
  omega

/-- Ring 4: Unified G96 Fail-Closed Gate Decision. -/
def g96GatePass (maxGap : Nat) (rec : RecursorAudit) (bw : BwEnergyBps)
    (vendiBps : Nat) (minVendiBps : Nat) (maxOrgBps : Nat) : Bool :=
  (maxGap == 0) &&
  rec.kernelValid &&
  (inferredRecGap rec == 0) &&
  (minVendiBps ≤ vendiBps) &&
  (eOrgBps bw ≤ maxOrgBps)

theorem g96_fail_closed_on_nonzero_gap (maxGap : Nat) (rec : RecursorAudit) (bw : BwEnergyBps)
    (vendiBps minVendiBps maxOrgBps : Nat)
    (hPos : 0 < maxGap) :
    g96GatePass maxGap rec bw vendiBps minVendiBps maxOrgBps = false := by
  have hne : (maxGap == 0) = false := by
    cases maxGap with
    | zero => omega
    | succ k => rfl
  simp [g96GatePass, hne]

theorem g96_fail_closed_on_transport_only (maxGap : Nat) (rec : RecursorAudit) (bw : BwEnergyBps)
    (vendiBps minVendiBps maxOrgBps : Nat)
    (hv : rec.kernelValid = true)
    (hno : rec.recursorEliminated = false) :
    g96GatePass maxGap rec bw vendiBps minVendiBps maxOrgBps = false := by
  have hg : inferredRecGap rec = 2 := transport_only_positive_gap rec hv hno
  simp [g96GatePass, hg]

theorem g96_fail_closed_on_org_shift (maxGap : Nat) (rec : RecursorAudit) (bw : BwEnergyBps)
    (vendiBps minVendiBps maxOrgBps : Nat)
    (hExceed : maxOrgBps < eOrgBps bw) :
    g96GatePass maxGap rec bw vendiBps minVendiBps maxOrgBps = false := by
  have hnot : ¬ (eOrgBps bw ≤ maxOrgBps) := by omega
  simp [g96GatePass, hnot]

theorem g96_fail_closed_on_low_vendi (maxGap : Nat) (rec : RecursorAudit) (bw : BwEnergyBps)
    (vendiBps minVendiBps maxOrgBps : Nat)
    (hLow : vendiBps < minVendiBps) :
    g96GatePass maxGap rec bw vendiBps minVendiBps maxOrgBps = false := by
  have hnot : ¬ (minVendiBps ≤ vendiBps) := by omega
  simp [g96GatePass, hnot]

end ProofGateG96

#print axioms ProofGateG96.gap_conservation
#print axioms ProofGateG96.propagate_gap_upper_bound
#print axioms ProofGateG96.transport_only_positive_gap
#print axioms ProofGateG96.bw_energy_conservation
#print axioms ProofGateG96.g96_fail_closed_on_nonzero_gap
#print axioms ProofGateG96.g96_fail_closed_on_transport_only
#print axioms ProofGateG96.g96_fail_closed_on_org_shift
#print axioms ProofGateG96.g96_fail_closed_on_low_vendi
