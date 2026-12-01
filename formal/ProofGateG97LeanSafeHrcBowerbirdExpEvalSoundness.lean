-- SPDX-License-Identifier: MIT
set_option autoImplicit false

/-
ProofGate G97 v1.0.0 Formal Soundness Kernel (Pure-Init Lean 4, zero Mathlib).
Grounds three 2026-11-27 arXiv frameworks in machine-checked universal invariants:
1. LeanSafeHRC (arXiv:2611.37697v1): executable runtime safety monitoring
   (policy soundness, risk monotonicity, prevention of unsafe continuation, minimal intervention).
2. Bowerbird (arXiv:2611.37943v1): dense step-level check reward and zero-regression
   strict-improvement playbook retention gate.
3. Exp-Eval (arXiv:2611.37828v1): criterion-level evidence grounding and budget-bounded
   convex active ensembling between student and teacher ratings.
-/

namespace ProofGateG97

-- ============================================================================
-- Ring 1: LeanSafeHRC Executable Runtime Safety Monitor (arXiv:2611.37697v1)
-- ============================================================================

inductive RiskLevel where
  | low
  | elevated
  | high
  | critical
  deriving DecidableEq, Repr

def RiskLevel.rank : RiskLevel → Nat
  | .low => 0
  | .elevated => 1
  | .high => 2
  | .critical => 3

inductive CanonicalAction where
  | cont
  | throttle
  | hold
  | estop
  deriving DecidableEq, Repr

def CanonicalAction.rank : CanonicalAction → Nat
  | .cont => 0
  | .throttle => 1
  | .hold => 2
  | .estop => 3

def evaluateRisk (proxRisk velRisk forceRisk : Nat) (emergency : Bool) : RiskLevel :=
  if emergency || proxRisk >= 3 || velRisk >= 3 || forceRisk >= 3 then
    .critical
  else if proxRisk == 2 || velRisk == 2 || forceRisk == 2 then
    .high
  else if proxRisk == 1 || velRisk == 1 || forceRisk == 1 then
    .elevated
  else
    .low

def selectCanonicalAction (r : RiskLevel) (emergency : Bool) : CanonicalAction :=
  if emergency then
    .estop
  else
    match r with
    | .low => .cont
    | .elevated => .throttle
    | .high => .hold
    | .critical => .estop

theorem emergency_always_estop (r : RiskLevel) :
    selectCanonicalAction r true = .estop := by
  rfl

theorem high_or_critical_prevents_continue (r : RiskLevel) (e : Bool)
    (h : r.rank ≥ 2) :
    selectCanonicalAction r e ≠ .cont := by
  cases e <;> cases r <;> simp [selectCanonicalAction, RiskLevel.rank] at h ⊢

theorem minimal_intervention_low_safe :
    selectCanonicalAction .low false = .cont := by
  rfl

theorem action_monotone_in_risk (r1 r2 : RiskLevel) (e : Bool)
    (h : r1.rank ≤ r2.rank) :
    (selectCanonicalAction r1 e).rank ≤ (selectCanonicalAction r2 e).rank := by
  cases e <;> cases r1 <;> cases r2 <;>
    simp [selectCanonicalAction, RiskLevel.rank, CanonicalAction.rank] at h ⊢

theorem action_monotone_in_emergency (r : RiskLevel) (e1 e2 : Bool)
    (h : e1 = true → e2 = true) :
    (selectCanonicalAction r e1).rank ≤ (selectCanonicalAction r e2).rank := by
  cases e1 <;> cases e2 <;> cases r <;>
    simp [selectCanonicalAction, CanonicalAction.rank] at h ⊢

theorem evalRisk_emergency_critical (p v f : Nat) :
    evaluateRisk p v f true = .critical := by
  simp [evaluateRisk]

theorem evalRisk_safe_zero (p v f : Nat) (hp : p = 0) (hv : v = 0) (hf : f = 0) :
    evaluateRisk p v f false = .low := by
  subst hp; subst hv; subst hf
  rfl

theorem monitor_prevents_unsafe_continuation (p v f : Nat) (e : Bool)
    (h : e = true ∨ p ≥ 2 ∨ v ≥ 2 ∨ f ≥ 2) :
    selectCanonicalAction (evaluateRisk p v f e) e ≠ .cont := by
  have hrank : (evaluateRisk p v f e).rank ≥ 2 := by
    unfold evaluateRisk
    by_cases hc : (e || decide (p ≥ 3) || decide (v ≥ 3) || decide (f ≥ 3)) = true
    · simp [hc, RiskLevel.rank]
    · have hne : e = false := by
        cases e with
        | false => rfl
        | true => exfalso; apply hc; simp
      have hp3 : ¬ (p ≥ 3) := by intro hx; apply hc; simp [hx]
      have hv3 : ¬ (v ≥ 3) := by intro hx; apply hc; simp [hx]
      have hf3 : ¬ (f ≥ 3) := by intro hx; apply hc; simp [hx]
      have hhigh : (p == 2 || v == 2 || f == 2) = true := by
        rcases h with he | hp2 | hv2 | hf2
        · simp [hne] at he
        · have : p = 2 := by omega
          simp [this]
        · have : v = 2 := by omega
          simp [this]
        · have : f = 2 := by omega
          simp [this]
      simp [hc, hhigh, RiskLevel.rank]
  exact high_or_critical_prevents_continue (evaluateRisk p v f e) e hrank

-- ============================================================================
-- Ring 2: Bowerbird Dense Step-Level Regression & Playbook Gate (arXiv:2611.37943v1)
-- ============================================================================

def stepReward (newlyPassed regressions turnCost wPass wReg : Nat) : Int :=
  Int.ofNat (newlyPassed * wPass) - Int.ofNat (regressions * wReg) - Int.ofNat turnCost

def playbookRetained (valNew valInc regressions turns turnBudget : Nat) : Bool :=
  decide (valNew > valInc ∧ regressions = 0 ∧ turns ≤ turnBudget)

theorem stepReward_monotone_pass (p1 p2 r c wp wr : Nat) (h : p1 ≤ p2) :
    stepReward p1 r c wp wr ≤ stepReward p2 r c wp wr := by
  unfold stepReward
  have hm : Int.ofNat (p1 * wp) ≤ Int.ofNat (p2 * wp) :=
    Int.ofNat_le.mpr (Nat.mul_le_mul_right wp h)
  omega

theorem stepReward_antitone_regression (p r1 r2 c wp wr : Nat) (h : r1 ≤ r2) :
    stepReward p r2 c wp wr ≤ stepReward p r1 c wp wr := by
  unfold stepReward
  have hm : Int.ofNat (r1 * wr) ≤ Int.ofNat (r2 * wr) :=
    Int.ofNat_le.mpr (Nat.mul_le_mul_right wr h)
  omega

theorem playbook_rejects_regression (vn vi r t tb : Nat) (hr : r > 0) :
    playbookRetained vn vi r t tb = false := by
  unfold playbookRetained
  simp [Nat.ne_of_gt hr]

theorem playbook_rejects_non_improvement (vn vi r t tb : Nat) (hv : vn ≤ vi) :
    playbookRetained vn vi r t tb = false := by
  unfold playbookRetained
  have hnot : ¬ (vn > vi) := by omega
  simp [hnot]

theorem playbook_rejects_over_budget (vn vi r t tb : Nat) (ht : t > tb) :
    playbookRetained vn vi r t tb = false := by
  unfold playbookRetained
  have hnot : ¬ (t ≤ tb) := by omega
  simp [hnot]

theorem playbook_accepts_strict_clean (vn vi t tb : Nat)
    (hv : vn > vi) (ht : t ≤ tb) :
    playbookRetained vn vi 0 t tb = true := by
  unfold playbookRetained
  simp [hv, ht]

-- ============================================================================
-- Ring 3: Exp-Eval Evidence-Grounded Active Ensembling (arXiv:2611.37828v1)
-- ============================================================================

def ensembleBps (rStudent rTeacher alphaBps : Nat) : Nat :=
  ((10000 - alphaBps) * rStudent + alphaBps * rTeacher) / 10000

def expEvalPass (evidenceCovBps minEvidenceBps queriesUsed queryBudget ensembleScore minScoreBps : Nat) : Bool :=
  decide (evidenceCovBps ≥ minEvidenceBps ∧ queriesUsed ≤ queryBudget ∧ ensembleScore ≥ minScoreBps)

theorem ensemble_alpha_zero (rs rt : Nat) :
    ensembleBps rs rt 0 = rs := by
  unfold ensembleBps
  omega

theorem ensemble_alpha_full (rs rt : Nat) :
    ensembleBps rs rt 10000 = rt := by
  unfold ensembleBps
  omega

theorem ensemble_between_bounds (rs rt a lo hi : Nat)
    (ha : a ≤ 10000)
    (h1 : lo ≤ rs) (h2 : rs ≤ hi)
    (h3 : lo ≤ rt) (h4 : rt ≤ hi) :
    lo ≤ ensembleBps rs rt a ∧ ensembleBps rs rt a ≤ hi := by
  unfold ensembleBps
  have hlo1 : (10000 - a) * lo ≤ (10000 - a) * rs := Nat.mul_le_mul_left _ h1
  have hlo2 : a * lo ≤ a * rt := Nat.mul_le_mul_left _ h3
  have hhi1 : (10000 - a) * rs ≤ (10000 - a) * hi := Nat.mul_le_mul_left _ h2
  have hhi2 : a * rt ≤ a * hi := Nat.mul_le_mul_left _ h4
  have hsplitLo : (10000 - a) * lo + a * lo = 10000 * lo := by
    rw [← Nat.add_mul, Nat.sub_add_cancel ha]
  have hsplitHi : (10000 - a) * hi + a * hi = 10000 * hi := by
    rw [← Nat.add_mul, Nat.sub_add_cancel ha]
  omega

theorem expeval_rejects_low_evidence (ev minEv q qb sc minSc : Nat) (h : ev < minEv) :
    expEvalPass ev minEv q qb sc minSc = false := by
  unfold expEvalPass
  have hnot : ¬ (ev ≥ minEv) := by omega
  simp [hnot]

theorem expeval_rejects_budget_exceeded (ev minEv q qb sc minSc : Nat) (h : q > qb) :
    expEvalPass ev minEv q qb sc minSc = false := by
  unfold expEvalPass
  have hnot : ¬ (q ≤ qb) := by omega
  simp [hnot]

theorem expeval_rejects_low_score (ev minEv q qb sc minSc : Nat) (h : sc < minSc) :
    expEvalPass ev minEv q qb sc minSc = false := by
  unfold expEvalPass
  have hnot : ¬ (sc ≥ minSc) := by omega
  simp [hnot]

-- ============================================================================
-- Ring 4: Fail-Closed G97 Composition
-- ============================================================================

def g97AllPass (r1 r2 r3 r4 : Bool) : Bool :=
  r1 && r2 && r3 && r4

theorem g97_fail_closed (r1 r2 r3 r4 : Bool) :
    g97AllPass r1 r2 r3 r4 = true ↔ (r1 = true ∧ r2 = true ∧ r3 = true ∧ r4 = true) := by
  cases r1 <;> cases r2 <;> cases r3 <;> cases r4 <;> simp [g97AllPass]

end ProofGateG97
