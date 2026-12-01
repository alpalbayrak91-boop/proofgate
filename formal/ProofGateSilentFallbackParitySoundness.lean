-- SPDX-License-Identifier: MIT
/-!
# ProofGate Silent-Fallback Unmasking & Differential Parity Soundness

Constructive Pure-Init Lean 4 formalization of the root-cause defect uncovered
during the independent audit of IS-PG-04:
1. Unguarded `Nat` truncating subtraction satisfies `req - provHi <= req - provLo` vacuously
   via `0 <= 0` when `req < provLo <= provHi`, whereas explicit domain guards `(provHi <= req)`
   yield exact non-truncating additive deficit conservation.
2. Dual-path verification wrappers that map missing imports to `Option.none` make conditional
   parity `(live != none -> live = mirror)` vacuously true in bare sandboxes and deterministically
   fail in production whenever `mirror` under-approximates `live` rejections.
3. Mandatory-live fail-closed composition (`mandatoryLiveGate`) and guard-synchronized mirrors
   eliminate both silent-import masking and live/mirror verdict divergence with zero
   `Classical.choice`, zero `Quot.sound`, and zero `decide`-only numeric shortcuts.
-/

set_option autoImplicit false
set_option warningAsError true

inductive GateDecision where
  | accept : GateDecision
  | rejectGate : GateDecision
  | rejectMissingLive : GateDecision
  | rejectParityMismatch : GateDecision

def optionalParity (liveOpt : Option Bool) (mirrorVal : Bool) : Bool :=
  match liveOpt with
  | Option.none => true
  | Option.some b =>
      match b, mirrorVal with
      | true, true => true
      | false, false => true
      | true, false => false
      | false, true => false

def sandboxLegacyAccepts (liveOpt : Option Bool) (mirrorVal : Bool) : Bool :=
  match liveOpt with
  | Option.none => mirrorVal
  | Option.some b =>
      match b, mirrorVal with
      | true, true => true
      | true, false => false
      | false, true => false
      | false, false => false

def mandatoryLiveGate (liveOpt : Option Bool) (mirrorVal : Bool) : GateDecision :=
  match liveOpt with
  | Option.none => GateDecision.rejectMissingLive
  | Option.some b =>
      match b, mirrorVal with
      | true, true => GateDecision.accept
      | false, false => GateDecision.rejectGate
      | true, false => GateDecision.rejectParityMismatch
      | false, true => GateDecision.rejectParityMismatch

structure SubTheoremSpec where
  baseHypsClean : Bool
  usesNatSub : Bool
  hasValidSubGuard : Bool

def liveNatSubAccepts (s : SubTheoremSpec) : Bool :=
  Bool.and s.baseHypsClean (Bool.or (Bool.not s.usesNatSub) s.hasValidSubGuard)

def legacyMirrorAccepts (s : SubTheoremSpec) : Bool :=
  s.baseHypsClean

def syncedMirrorAccepts (s : SubTheoremSpec) : Bool :=
  Bool.and s.baseHypsClean (Bool.or (Bool.not s.usesNatSub) s.hasValidSubGuard)

def shiftedGateScoreBps
    (d : GateDecision)
    (tierStep tierGap marginBps bonusBps : Nat) : Nat :=
  match d with
  | GateDecision.accept => (tierStep + tierGap) + marginBps + bonusBps
  | GateDecision.rejectGate => tierStep + tierGap
  | GateDecision.rejectMissingLive => tierStep
  | GateDecision.rejectParityMismatch => 0

structure TripleDemoProfile where
  ex1Live : Option Bool
  ex1Mirror : Bool
  ex2Live : Option Bool
  ex2Mirror : Bool
  ex3Live : Option Bool
  ex3Mirror : Bool

def isAcceptDecision (d : GateDecision) : Bool :=
  match d with
  | GateDecision.accept => true
  | GateDecision.rejectGate => false
  | GateDecision.rejectMissingLive => false
  | GateDecision.rejectParityMismatch => false

def isRejectGateDecision (d : GateDecision) : Bool :=
  match d with
  | GateDecision.accept => false
  | GateDecision.rejectGate => true
  | GateDecision.rejectMissingLive => false
  | GateDecision.rejectParityMismatch => false

def suiteVerified (p : TripleDemoProfile) : Bool :=
  Bool.and
    (isAcceptDecision (mandatoryLiveGate p.ex1Live p.ex1Mirror))
    (Bool.and
      (isRejectGateDecision (mandatoryLiveGate p.ex2Live p.ex2Mirror))
      (isRejectGateDecision (mandatoryLiveGate p.ex3Live p.ex3Mirror)))

theorem t01_nat_truncating_sub_false_witness
    (req provLo provHi : Nat)
    (h_under : req + 1 ≤ provLo)
    (h_ord : provLo ≤ provHi) :
    req - provHi = 0 ∧ req - provLo = 0 ∧ req - provHi ≤ req - provLo := by
  have h_req_lo : req ≤ provLo := Nat.le_of_succ_le h_under
  have h_req_hi : req ≤ provHi := Nat.le_trans h_req_lo h_ord
  exact ⟨Nat.sub_eq_zero_of_le h_req_hi,
         Nat.sub_eq_zero_of_le h_req_lo,
         Nat.sub_le_sub_left h_ord req⟩

theorem t02_guarded_deficit_conservation
    (provLo provHi req : Nat)
    (h_ord : provLo ≤ provHi)
    (h_bound : provHi ≤ req) :
    (req - provHi) + (provHi - provLo) = req - provLo := by
  have h_lo_req : provLo ≤ req := Nat.le_trans h_ord h_bound
  apply Nat.add_right_cancel (m := provLo)
  rw [Nat.add_assoc, Nat.sub_add_cancel h_ord, Nat.sub_add_cancel h_bound, Nat.sub_add_cancel h_lo_req]

theorem t03_guarded_deficit_antitone
    (provLo provHi req : Nat)
    (h_ord : provLo ≤ provHi)
    (h_bound : provHi ≤ req) :
    req - provHi ≤ req - provLo ∧ provLo ≤ req :=
  ⟨Nat.sub_le_sub_left h_ord req, Nat.le_trans h_ord h_bound⟩

theorem t04_join_supply_zero_deficit
    (prov extra req : Nat)
    (h_req : req ≤ prov) :
    req - Nat.max prov extra = 0 :=
  Nat.sub_eq_zero_of_le (Nat.le_trans h_req (Nat.le_max_left prov extra))

theorem t05_silent_none_vacuous_parity
    (mirrorVal : Bool) :
    optionalParity Option.none mirrorVal = true :=
  rfl

theorem t06_underapprox_mirror_creates_production_crash
    (s : SubTheoremSpec)
    (h_clean : s.baseHypsClean = true)
    (h_sub : s.usesNatSub = true)
    (h_unguarded : s.hasValidSubGuard = false) :
    sandboxLegacyAccepts Option.none (legacyMirrorAccepts s) = true ∧
    optionalParity (Option.some (liveNatSubAccepts s)) (legacyMirrorAccepts s) = false := by
  cases s with
  | mk b u g =>
    rw [show b = true from h_clean, show u = true from h_sub, show g = false from h_unguarded]
    exact ⟨rfl, rfl⟩

theorem t07_fail_closed_mandatory_live_blocks_missing_import
    (mirrorVal : Bool) :
    mandatoryLiveGate Option.none mirrorVal = GateDecision.rejectMissingLive ∧
    mandatoryLiveGate Option.none mirrorVal ≠ GateDecision.accept :=
  ⟨rfl, fun h => GateDecision.noConfusion h⟩

theorem t08_mandatory_live_accept_iff_both_true
    (liveOpt : Option Bool)
    (mirrorVal : Bool) :
    isAcceptDecision (mandatoryLiveGate liveOpt mirrorVal) = true ↔
      (liveOpt = Option.some true ∧ mirrorVal = true) := by
  constructor
  · intro h
    cases liveOpt with
    | none => exact Bool.noConfusion h
    | some l =>
      cases l with
      | true =>
        cases mirrorVal with
        | true => exact ⟨rfl, rfl⟩
        | false => exact Bool.noConfusion h
      | false =>
        cases mirrorVal with
        | true => exact Bool.noConfusion h
        | false => exact Bool.noConfusion h
  · rintro ⟨hl, hm⟩
    rw [hl, hm]
    rfl

theorem t09_mandatory_live_reject_gate_iff_both_false
    (liveOpt : Option Bool)
    (mirrorVal : Bool) :
    isRejectGateDecision (mandatoryLiveGate liveOpt mirrorVal) = true ↔
      (liveOpt = Option.some false ∧ mirrorVal = false) := by
  constructor
  · intro h
    cases liveOpt with
    | none => exact Bool.noConfusion h
    | some l =>
      cases l with
      | true =>
        cases mirrorVal with
        | true => exact Bool.noConfusion h
        | false => exact Bool.noConfusion h
      | false =>
        cases mirrorVal with
        | true => exact Bool.noConfusion h
        | false => exact ⟨rfl, rfl⟩
  · rintro ⟨hl, hm⟩
    rw [hl, hm]
    rfl

theorem t10_mandatory_live_rejects_mismatch
    (liveVal : Bool) :
    mandatoryLiveGate (Option.some liveVal) (Bool.not liveVal) = GateDecision.rejectParityMismatch := by
  cases liveVal <;> rfl

theorem t11_synced_natsub_mirror_eliminates_gap
    (s : SubTheoremSpec) :
    liveNatSubAccepts s = syncedMirrorAccepts s ∧
    optionalParity (Option.some (liveNatSubAccepts s)) (syncedMirrorAccepts s) = true := by
  cases s with
  | mk b u g =>
    cases b <;> cases u <;> cases g <;> exact ⟨rfl, rfl⟩

theorem t12_strict_score_separation_margin
    (d : GateDecision)
    (tierStep tierGap marginBps bonusBps : Nat)
    (h_rej : d ≠ GateDecision.accept) :
    shiftedGateScoreBps d tierStep tierGap marginBps bonusBps + marginBps ≤
      shiftedGateScoreBps GateDecision.accept tierStep tierGap marginBps bonusBps := by
  have h_base :
      ∀ x : Nat, x ≤ tierStep + tierGap →
        x + marginBps ≤ (tierStep + tierGap) + marginBps + bonusBps := by
    intro x hx
    exact Nat.le_trans
      (Nat.add_le_add_right hx marginBps)
      (Nat.le_add_right ((tierStep + tierGap) + marginBps) bonusBps)
  cases d with
  | accept => exact absurd rfl h_rej
  | rejectGate =>
    exact h_base (tierStep + tierGap) (Nat.le_refl (tierStep + tierGap))
  | rejectMissingLive =>
    exact h_base tierStep (Nat.le_add_right tierStep tierGap)
  | rejectParityMismatch =>
    exact h_base 0 (Nat.zero_le (tierStep + tierGap))

theorem t13_three_example_canonical_profile_soundness
    (p : TripleDemoProfile) :
    suiteVerified p = true ↔
      (p.ex1Live = Option.some true ∧ p.ex1Mirror = true ∧
       p.ex2Live = Option.some false ∧ p.ex2Mirror = false ∧
       p.ex3Live = Option.some false ∧ p.ex3Mirror = false) := by
  constructor
  · intro h
    unfold suiteVerified at h
    have ⟨h1, h23⟩ := Bool.and_eq_true_iff.mp h
    have ⟨h2, h3⟩ := Bool.and_eq_true_iff.mp h23
    have ⟨e1a, e1b⟩ := (t08_mandatory_live_accept_iff_both_true p.ex1Live p.ex1Mirror).mp h1
    have ⟨e2a, e2b⟩ := (t09_mandatory_live_reject_gate_iff_both_false p.ex2Live p.ex2Mirror).mp h2
    have ⟨e3a, e3b⟩ := (t09_mandatory_live_reject_gate_iff_both_false p.ex3Live p.ex3Mirror).mp h3
    exact ⟨e1a, e1b, e2a, e2b, e3a, e3b⟩
  · rintro ⟨e1a, e1b, e2a, e2b, e3a, e3b⟩
    unfold suiteVerified
    have h1 : isAcceptDecision (mandatoryLiveGate p.ex1Live p.ex1Mirror) = true :=
      (t08_mandatory_live_accept_iff_both_true p.ex1Live p.ex1Mirror).mpr ⟨e1a, e1b⟩
    have h2 : isRejectGateDecision (mandatoryLiveGate p.ex2Live p.ex2Mirror) = true :=
      (t09_mandatory_live_reject_gate_iff_both_false p.ex2Live p.ex2Mirror).mpr ⟨e2a, e2b⟩
    have h3 : isRejectGateDecision (mandatoryLiveGate p.ex3Live p.ex3Mirror) = true :=
      (t09_mandatory_live_reject_gate_iff_both_false p.ex3Live p.ex3Mirror).mpr ⟨e3a, e3b⟩
    rw [h1, h2, h3]
    rfl

#print axioms t01_nat_truncating_sub_false_witness
#print axioms t02_guarded_deficit_conservation
#print axioms t03_guarded_deficit_antitone
#print axioms t04_join_supply_zero_deficit
#print axioms t05_silent_none_vacuous_parity
#print axioms t06_underapprox_mirror_creates_production_crash
#print axioms t07_fail_closed_mandatory_live_blocks_missing_import
#print axioms t08_mandatory_live_accept_iff_both_true
#print axioms t09_mandatory_live_reject_gate_iff_both_false
#print axioms t10_mandatory_live_rejects_mismatch
#print axioms t11_synced_natsub_mirror_eliminates_gap
#print axioms t12_strict_score_separation_margin
#print axioms t13_three_example_canonical_profile_soundness
