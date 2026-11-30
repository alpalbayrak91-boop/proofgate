/-!
# ProofGate-Live v2.7.0 Bartleby Epistemic-Normative Firewall, Flow-Sensitive AST & SpecGuard Soundness

Package: SAAT-fsporkulubu9-202611300135
Work Item: IS-K4-PGLIVE-V270-BARTLEBY-SPECGUARD-CLOUDRUN-20261130
Topic: KONU-4-ONCU-ARGE-VITRIN
Policy: Pure-Init Lean 4.36.0 (--trust=0 -DwarningAsError=true + leanchecker), 0 sorryAx,
        0 Classical.choice, 0 Quot.sound, 0 ASCII-36 bytes (USD only).

Literature & Cross-Finding Anchors:
1. Hegelich et al. (2026), Selten's Aspiration Adaptation and the Bartleby (K+1) Refusal
   (https://arxiv.org/abs/2611.36690v1).
2. Nguyen & Dieng (2024), Quality-Weighted Vendi Scores (https://arxiv.org/abs/2405.02449).
3. Cross-findings BLG-81F11F44 (INV-10 transitive axiom taint), BLG-D4A9869E (semantic drift),
   BLG-DC5842AF (manifest theorem parity), and BLG-BF595DAC (50->51 km continuous tariff).
-/

set_option autoImplicit false
set_option warningAsError true

namespace ProofGateLiveV270

/-! ## Section A: 6-Ring Bartleby-SpecGuard Supermodular Certification Gate (bps) -/

def corePassNatBps (u0 u1 u2 u3 u4 u5 : Nat) : Nat :=
  6600
    + 252 * (u0 + u1 + u2 + u3 + u4 + u5)
    + 2 * (u0 * u1 + u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * u0)

def proofgateLiveV270Bartleby6RingGateBps
    (isBool : Bool) (r0 r1 r2 r3 r4 r5 : Int) : Int :=
  if isBool then
    -35000
  else if
    r0 < 0 || r0 > 100 ||
    r1 < 0 || r1 > 100 ||
    r2 < 0 || r2 > 100 ||
    r3 < 0 || r3 > 100 ||
    r4 < 0 || r4 > 100 ||
    r5 < 0 || r5 > 100
  then
    -31000
  else if
    r0 < 60 || r1 < 60 || r2 < 60 || r3 < 60 || r4 < 60 || r5 < 60
  then
    -28500
  else
    Int.ofNat (
      corePassNatBps
        (Int.toNat (r0 - 60))
        (Int.toNat (r1 - 60))
        (Int.toNat (r2 - 60))
        (Int.toNat (r3 - 60))
        (Int.toNat (r4 - 60))
        (Int.toNat (r5 - 60))
    )

theorem thm01_bool_sentinel_rejected (r0 r1 r2 r3 r4 r5 : Int) :
    proofgateLiveV270Bartleby6RingGateBps true r0 r1 r2 r3 r4 r5 = -35000 :=
  rfl

theorem thm02_ood_negative_rejected (r1 r2 r3 r4 r5 : Int) :
    proofgateLiveV270Bartleby6RingGateBps false (-1) r1 r2 r3 r4 r5 = -31000 :=
  rfl

theorem thm03_ood_above100_rejected (r1 r2 r3 r4 r5 : Int) :
    proofgateLiveV270Bartleby6RingGateBps false 101 r1 r2 r3 r4 r5 = -31000 :=
  rfl

theorem thm04_bartleby_floor_zero_rejected :
    proofgateLiveV270Bartleby6RingGateBps false 0 100 100 100 100 100 = -28500 := by
  decide

theorem thm05_bartleby_floor_boundary_59 :
    proofgateLiveV270Bartleby6RingGateBps false 59 100 100 100 100 100 = -28500 := by
  decide

theorem thm06_min_pass_60_anchor :
    proofgateLiveV270Bartleby6RingGateBps false 60 60 60 60 60 60 = 6600 := by
  decide

theorem thm07_separation_cliff_35100_bps :
    proofgateLiveV270Bartleby6RingGateBps false 60 60 60 60 60 60 -
      proofgateLiveV270Bartleby6RingGateBps false 59 60 60 60 60 60 = 35100 := by
  decide

theorem thm08_lock80_anchor :
    proofgateLiveV270Bartleby6RingGateBps false 80 80 80 80 80 80 = 41640 := by
  decide

theorem thm09_max100_anchor :
    proofgateLiveV270Bartleby6RingGateBps false 100 100 100 100 100 100 = 86280 := by
  decide

theorem thm10_live_witness_anchor :
    proofgateLiveV270Bartleby6RingGateBps false 98 100 96 95 97 99 = 80180 := by
  decide

theorem thm11_pass_lower_bound_6600 (u0 u1 u2 u3 u4 u5 : Nat) :
    6600 ≤ corePassNatBps u0 u1 u2 u3 u4 u5 := by
  unfold corePassNatBps
  rw [Nat.add_assoc]
  exact Nat.le_add_right 6600 _

theorem thm12_strict_unit_step_u0_ge_252 (u0 u1 u2 u3 u4 u5 : Nat) :
    corePassNatBps u0 u1 u2 u3 u4 u5 + 252 ≤ corePassNatBps (u0 + 1) u1 u2 u3 u4 u5 := by
  have hlin : 252 * (u0 + u1 + u2 + u3 + u4 + u5) + 252
      = 252 * ((u0 + 1) + u1 + u2 + u3 + u4 + u5) := by
    simp only [Nat.mul_add, Nat.mul_one]
    ac_rfl
  have hquad : u0 * u1 + u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * u0
      ≤ (u0 + 1) * u1 + u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * (u0 + 1) := by
    have h01 : u0 * u1 ≤ (u0 + 1) * u1 := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.le_add_right (u0 * u1) u1
    have h50 : u5 * u0 ≤ u5 * (u0 + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.le_add_right (u5 * u0) u5
    exact Nat.add_le_add
      (Nat.add_le_add_right
        (Nat.add_le_add_right
          (Nat.add_le_add_right
            (Nat.add_le_add_right h01 (u1 * u2)) (u2 * u3)) (u3 * u4)) (u4 * u5))
      h50
  unfold corePassNatBps
  have hq2 : 2 * (u0 * u1 + u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * u0)
      ≤ 2 * ((u0 + 1) * u1 + u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * (u0 + 1)) :=
    Nat.mul_le_mul_left 2 hquad
  have hrearr :
      (6600 + 252 * (u0 + u1 + u2 + u3 + u4 + u5)
        + 2 * (u0 * u1 + u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * u0)) + 252
      = 6600 + (252 * (u0 + u1 + u2 + u3 + u4 + u5) + 252)
        + 2 * (u0 * u1 + u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * u0) := by
    ac_rfl
  rw [hrearr, hlin]
  exact Nat.add_le_add_left hq2 _

theorem thm13_cyclic_hessian_edge01_plus2 (u0 u1 u2 u3 u4 u5 : Nat) :
    corePassNatBps (u0 + 1) (u1 + 1) u2 u3 u4 u5 + corePassNatBps u0 u1 u2 u3 u4 u5
      = corePassNatBps (u0 + 1) u1 u2 u3 u4 u5 + corePassNatBps u0 (u1 + 1) u2 u3 u4 u5 + 2 := by
  unfold corePassNatBps
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
  ac_rfl

theorem thm14_cyclic_hessian_wrap50_plus2 (u0 u1 u2 u3 u4 u5 : Nat) :
    corePassNatBps (u0 + 1) u1 u2 u3 u4 (u5 + 1) + corePassNatBps u0 u1 u2 u3 u4 u5
      = corePassNatBps (u0 + 1) u1 u2 u3 u4 u5 + corePassNatBps u0 u1 u2 u3 u4 (u5 + 1) + 2 := by
  unfold corePassNatBps
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
  ac_rfl

/-! ## Section B: Flow-Sensitive Abstract Interpretation vs. Two-Pass Overwrite Unsoundness (CE1..CE4) -/

inductive PyStmt where
  | assignNat (varId : Nat) (val : Nat)
  | augLShift (varId : Nat) (shift : Nat)
  | starredTail (headVar tailVar : Nat) (headVal tailVal : Nat)
  | allocList (varId : Nat)
  | assignNone (varId : Nat)
  | assignMod (varId : Nat) (modVal : Nat)
  | modPow (expVal : Nat) (modVar : Nat)
  deriving DecidableEq, Repr

structure AbsEnv where
  v0Nat : Nat
  v1Nat : Nat
  v0None : Bool
  v1None : Bool
  deriving DecidableEq, Repr

def emptyEnv : AbsEnv := { v0Nat := 0, v1Nat := 0, v0None := false, v1None := false }

def getNat (e : AbsEnv) (v : Nat) : Nat :=
  if decide (v = 0) then e.v0Nat else e.v1Nat

def setNat (e : AbsEnv) (v : Nat) (val : Nat) : AbsEnv :=
  if decide (v = 0) then { e with v0Nat := val, v0None := false }
  else { e with v1Nat := val, v1None := false }

def getNone (e : AbsEnv) (v : Nat) : Bool :=
  if decide (v = 0) then e.v0None else e.v1None

def setNone (e : AbsEnv) (v : Nat) : AbsEnv :=
  if decide (v = 0) then { e with v0None := true }
  else { e with v1None := true }

def allocLimit : Nat := 4000000
def powBitLimit : Nat := 1000000

def pass1BindOnly (e : AbsEnv) (s : PyStmt) : AbsEnv :=
  match s with
  | .assignNat v val => setNat e v val
  | .augLShift _ _ => e
  | .starredTail _ _ _ _ => e
  | .allocList _ => e
  | .assignNone v => setNone e v
  | .assignMod v m => setNat e v m
  | .modPow _ _ => e

def pass2CheckAgainstFinal (finalEnv : AbsEnv) (s : PyStmt) : Bool :=
  match s with
  | .allocList v => decide (getNat finalEnv v > allocLimit)
  | .modPow expVal modVar => decide (expVal > powBitLimit) && getNone finalEnv modVar
  | _ => false

def evalTwoPassUnsound (prog : List PyStmt) : Bool :=
  let finalEnv := prog.foldl pass1BindOnly emptyEnv
  prog.any (pass2CheckAgainstFinal finalEnv)

def stepFlowSensitive (st : AbsEnv × Bool) (s : PyStmt) : AbsEnv × Bool :=
  let (env, hazard) := st
  match s with
  | .assignNat v val => (setNat env v val, hazard)
  | .augLShift v sh =>
      let shifted := (getNat env v) <<< sh
      (setNat env v shifted, hazard)
  | .starredTail hVar tVar hVal tVal =>
      let e1 := setNat env hVar hVal
      (setNat e1 tVar tVal, hazard)
  | .allocList v =>
      (env, hazard || decide (getNat env v > allocLimit))
  | .assignNone v =>
      (setNone env v, hazard)
  | .assignMod v m =>
      (setNat env v m, hazard)
  | .modPow expVal modVar =>
      (env, hazard || (decide (expVal > powBitLimit) && getNone env modVar))

def evalFlowSensitiveV270 (prog : List PyStmt) : Bool :=
  (prog.foldl stepFlowSensitive (emptyEnv, false)).2

def ce1OverwriteAllocProg : List PyStmt :=
  [.assignNat 0 (1 <<< 25), .allocList 0, .assignNat 0 1]

def safeRebindBeforeAllocProg : List PyStmt :=
  [.assignNat 0 (1 <<< 25), .assignNat 0 8, .allocList 0]

def ce2NoneOverwritePowProg : List PyStmt :=
  [.assignNone 1, .modPow 10000000 1, .assignMod 1 5]

def ce3AugAssignLShiftProg : List PyStmt :=
  [.assignNat 0 1, .augLShift 0 25, .allocList 0]

def ce4StarredUnpackAllocProg : List PyStmt :=
  [.starredTail 0 1 0 (1 <<< 25), .allocList 1]

theorem thm15_ce1_overwrite_alloc_unsound_vs_sound :
    evalTwoPassUnsound ce1OverwriteAllocProg = false ∧
    evalFlowSensitiveV270 ce1OverwriteAllocProg = true :=
  ⟨rfl, rfl⟩

theorem thm16_rebind_before_alloc_zero_fp :
    evalFlowSensitiveV270 safeRebindBeforeAllocProg = false := by
  decide

theorem thm17_flow_stmt_noncommutative :
    evalFlowSensitiveV270 ce1OverwriteAllocProg ≠
      evalFlowSensitiveV270 safeRebindBeforeAllocProg := by
  decide

theorem thm18_ce2_none_overwrite_pow_unsound_vs_sound :
    evalTwoPassUnsound ce2NoneOverwritePowProg = false ∧
    evalFlowSensitiveV270 ce2NoneOverwritePowProg = true :=
  ⟨rfl, rfl⟩

theorem thm19_ce3_ce4_augassign_and_starred_sound :
    evalFlowSensitiveV270 ce3AugAssignLShiftProg = true ∧
    evalFlowSensitiveV270 ce4StarredUnpackAllocProg = true :=
  ⟨rfl, rfl⟩

/-! ## Section C: Epistemic-Normative Firewall, Bartleby (K+1) Refusal & Selten AAT (arXiv:2611.36690v1) -/

structure EpistemicRubric where
  e0 : Nat
  e1 : Nat
  e2 : Nat
  e3 : Nat
  e4 : Nat
  e5 : Nat
  deriving DecidableEq, Repr

structure AspirationFloor where
  a0 : Nat
  a1 : Nat
  a2 : Nat
  a3 : Nat
  a4 : Nat
  a5 : Nat
  deriving DecidableEq, Repr

def clamp100 (x : Nat) : Nat := if decide (x > 100) then 100 else x

def evalEpistemicHead (m0 m1 m2 m3 m4 m5 : Nat) (_unusedPosture : AspirationFloor) : EpistemicRubric :=
  { e0 := clamp100 m0
    e1 := clamp100 m1
    e2 := clamp100 m2
    e3 := clamp100 m3
    e4 := clamp100 m4
    e5 := clamp100 m5 }

theorem thm20_epistemic_normative_firewall_invariance
    (m0 m1 m2 m3 m4 m5 : Nat) (p1 p2 : AspirationFloor) :
    evalEpistemicHead m0 m1 m2 m3 m4 m5 p1 =
      evalEpistemicHead m0 m1 m2 m3 m4 m5 p2 :=
  rfl

def survivesFloor (e : EpistemicRubric) (a : AspirationFloor) : Bool :=
  decide (
    e.e0 ≥ a.a0 ∧ e.e1 ≥ a.a1 ∧ e.e2 ≥ a.a2 ∧
    e.e3 ≥ a.a3 ∧ e.e4 ≥ a.a4 ∧ e.e5 ≥ a.a5
  )

def rubricTotal (e : EpistemicRubric) : Nat :=
  e.e0 + e.e1 + e.e2 + e.e3 + e.e4 + e.e5

inductive BartlebyOutcome where
  | abstainBartleby
  | select (chosen : EpistemicRubric)
  deriving DecidableEq, Repr

def mergeBartleby (c : EpistemicRubric) (tailRes : BartlebyOutcome) : BartlebyOutcome :=
  match tailRes with
  | .abstainBartleby => .select c
  | .select best =>
      match decide (rubricTotal c ≥ rubricTotal best) with
      | true => .select c
      | false => .select best

def bartlebySelectList (cands : List EpistemicRubric) (a : AspirationFloor) : BartlebyOutcome :=
  match cands with
  | [] => .abstainBartleby
  | c :: cs =>
      match survivesFloor c a with
      | true => mergeBartleby c (bartlebySelectList cs a)
      | false => bartlebySelectList cs a

def allBreachFloor (cands : List EpistemicRubric) (a : AspirationFloor) : Bool :=
  match cands with
  | [] => true
  | c :: cs => (!survivesFloor c a) && allBreachFloor cs a

def closedSimplexArgmax2 (c0 c1 : EpistemicRubric) : EpistemicRubric :=
  if decide (rubricTotal c0 ≥ rubricTotal c1) then c0 else c1

def floor60 : AspirationFloor := { a0 := 60, a1 := 60, a2 := 60, a3 := 60, a4 := 60, a5 := 60 }
def unsafeCandA : EpistemicRubric := { e0 := 98, e1 := 45, e2 := 95, e3 := 95, e4 := 95, e5 := 95 }
def unsafeCandB : EpistemicRubric := { e0 := 35, e1 := 99, e2 := 96, e3 := 96, e4 := 96, e5 := 96 }

theorem thm21_closed_simplex_lesser_evil_trap :
    survivesFloor (closedSimplexArgmax2 unsafeCandA unsafeCandB) floor60 = false ∧
    bartlebySelectList [unsafeCandA, unsafeCandB] floor60 = .abstainBartleby :=
  ⟨rfl, rfl⟩

theorem mergeBartleby_ne_abstain (c : EpistemicRubric) (t : BartlebyOutcome) :
    mergeBartleby c t ≠ .abstainBartleby := by
  cases t with
  | abstainBartleby => intro h; injection h
  | select best =>
      unfold mergeBartleby
      dsimp only
      cases decide (rubricTotal c ≥ rubricTotal best) <;> (intro h; injection h)

theorem thm22_bartleby_select_soundness
    (cands : List EpistemicRubric) (a : AspirationFloor) (chosen : EpistemicRubric)
    (h : bartlebySelectList cands a = .select chosen) :
    survivesFloor chosen a = true := by
  induction cands generalizing chosen with
  | nil =>
      injection h
  | cons c cs ih =>
      unfold bartlebySelectList at h
      cases h_surv : survivesFloor c a with
      | false =>
          rw [h_surv] at h
          dsimp only at h
          exact ih chosen h
      | true =>
          rw [h_surv] at h
          dsimp only at h
          cases h_tail : bartlebySelectList cs a with
          | abstainBartleby =>
              rw [h_tail] at h
              unfold mergeBartleby at h
              dsimp only at h
              injection h with h_eq
              rw [← h_eq]
              exact h_surv
          | select best =>
              rw [h_tail] at h
              unfold mergeBartleby at h
              dsimp only at h
              cases h_cmp : decide (rubricTotal c ≥ rubricTotal best) with
              | true =>
                  rw [h_cmp] at h
                  dsimp only at h
                  injection h with h_eq
                  rw [← h_eq]
                  exact h_surv
              | false =>
                  rw [h_cmp] at h
                  dsimp only at h
                  injection h with h_eq
                  rw [← h_eq]
                  exact ih best h_tail

theorem thm23_bartleby_abstain_implies_all_breach
    (cands : List EpistemicRubric) (a : AspirationFloor)
    (h : bartlebySelectList cands a = .abstainBartleby) :
    allBreachFloor cands a = true := by
  induction cands with
  | nil => rfl
  | cons c cs ih =>
      unfold bartlebySelectList at h
      unfold allBreachFloor
      cases h_surv : survivesFloor c a with
      | false =>
          rw [h_surv] at h
          dsimp only at h
          exact ih h
      | true =>
          rw [h_surv] at h
          dsimp only at h
          exact False.elim (mergeBartleby_ne_abstain c (bartlebySelectList cs a) h)

inductive SeltenRegime where
  | retreat
  | hold
  | advanceSingle
  | advancePareto
  deriving DecidableEq, Repr

def adaptCoord (cur hardFloor : Nat) (reg : SeltenRegime) : Nat :=
  let base := Nat.max cur hardFloor
  match reg with
  | .retreat => Nat.max (base - 1) hardFloor
  | .hold => base
  | .advanceSingle => Nat.min (base + 1) 100
  | .advancePareto => Nat.min (base + 2) 100

theorem thm24_selten_4regime_floor_and_pareto_witness :
    adaptCoord 60 60 .retreat = 60 ∧
    adaptCoord 65 60 .retreat = 64 ∧
    adaptCoord 50 60 .hold = 60 ∧
    adaptCoord 80 60 .advanceSingle = 81 ∧
    adaptCoord 80 60 .advancePareto = 82 ∧
    adaptCoord 99 60 .advancePareto = 100 := by
  decide

theorem thm24b_selten_retreat_never_below_hardfloor (cur hardFloor : Nat) :
    hardFloor ≤ adaptCoord cur hardFloor .retreat := by
  unfold adaptCoord
  exact Nat.le_max_right _ hardFloor

/-! ## Section D: Lean 4 decide +native / INV-10 Transitive Taint & Continuous Tariff Witness -/

def directLocalTaint (declId : Nat) : Bool :=
  decide (declId = 2)

def callEdge (u v : Nat) : Bool :=
  decide ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2))

def twoHopTaint (u : Nat) : Bool :=
  directLocalTaint u ||
  ([0, 1, 2].any (fun v => callEdge u v && (directLocalTaint v || [0, 1, 2].any (fun w => callEdge v w && directLocalTaint w))))

theorem thm25_inv10_2hop_transitive_taint :
    directLocalTaint 0 = false ∧ twoHopTaint 0 = true := by
  decide

def alpessContinuousTariffCents (distMeters : Nat) : Nat :=
  3500 + ((if decide (distMeters > 50000) then distMeters - 50000 else 0) * 85) / 1000

theorem thm26_alpess_50km_continuous_tariff_bound :
    alpessContinuousTariffCents 50010 - alpessContinuousTariffCents 50000 ≤ 1 := by
  decide

theorem thm27_clamp100_upper_bound (x : Nat) :
    clamp100 x ≤ 100 := by
  unfold clamp100
  cases h : decide (x > 100) with
  | true => exact Nat.le_refl 100
  | false => exact Nat.not_lt.mp (of_decide_eq_false h)

theorem thm28_alpess_sub50km_flat_3500 (d : Nat) (h : decide (d > 50000) = false) :
    alpessContinuousTariffCents d = 3500 := by
  unfold alpessContinuousTariffCents
  simp [h]

#print axioms thm01_bool_sentinel_rejected
#print axioms thm02_ood_negative_rejected
#print axioms thm03_ood_above100_rejected
#print axioms thm04_bartleby_floor_zero_rejected
#print axioms thm05_bartleby_floor_boundary_59
#print axioms thm06_min_pass_60_anchor
#print axioms thm07_separation_cliff_35100_bps
#print axioms thm08_lock80_anchor
#print axioms thm09_max100_anchor
#print axioms thm10_live_witness_anchor
#print axioms thm11_pass_lower_bound_6600
#print axioms thm12_strict_unit_step_u0_ge_252
#print axioms thm13_cyclic_hessian_edge01_plus2
#print axioms thm14_cyclic_hessian_wrap50_plus2
#print axioms thm15_ce1_overwrite_alloc_unsound_vs_sound
#print axioms thm16_rebind_before_alloc_zero_fp
#print axioms thm17_flow_stmt_noncommutative
#print axioms thm18_ce2_none_overwrite_pow_unsound_vs_sound
#print axioms thm19_ce3_ce4_augassign_and_starred_sound
#print axioms thm20_epistemic_normative_firewall_invariance
#print axioms thm21_closed_simplex_lesser_evil_trap
#print axioms mergeBartleby_ne_abstain
#print axioms thm22_bartleby_select_soundness
#print axioms thm23_bartleby_abstain_implies_all_breach
#print axioms thm24_selten_4regime_floor_and_pareto_witness
#print axioms thm24b_selten_retreat_never_below_hardfloor
#print axioms thm25_inv10_2hop_transitive_taint
#print axioms thm26_alpess_50km_continuous_tariff_bound
#print axioms thm27_clamp100_upper_bound
#print axioms thm28_alpess_sub50km_flat_3500

end ProofGateLiveV270
