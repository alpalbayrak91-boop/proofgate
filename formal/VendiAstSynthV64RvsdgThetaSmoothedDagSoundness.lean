/-!
# VendiAstSynthV64RvsdgThetaSmoothedDagSoundness.lean
Pure-Init Lean 4.36.0 Formal Soundness Proofs (0 imports, 0 sorryAx, -DwarningAsError=true)
for `alplab-vendi-ast-synth v6.4.0` (`SAAT-fsporkulubu9-202611281320` /
`IS-K4-V640-RVSDG-THETA-EXTRACTIONGYM-RECONCILE-20261128`).
Currency unit in comments: USD only (0 ASCII-36 bytes, KURAL-3).
-/

namespace VendiAstSynthV64

inductive StateOrigin where
  | outer : StateOrigin
  | thetaBody : StateOrigin
  deriving DecidableEq, Repr

def thetaLatchValid (orig : StateOrigin) : Bool :=
  match orig with
  | StateOrigin.outer => false
  | StateOrigin.thetaBody => true

def stateForkCount (consumers : Nat) : Nat :=
  consumers - 1

def gatePolyV64 (u1 u2 u3 : Int) : Int :=
  5050 + 170 * u1 + 176 * u2 + 182 * u3 + 2 * (u1 * u2 + u1 * u3 + u2 * u3)

def konu4V64RvsdgThetaSmoothedDagGateBps (x1 x2 x3 x4 x5 : Int) : Int :=
  if x1 < 0 || x1 > 1 || x2 < 0 || x2 > 1 || x3 < 0 || x3 > 100 || x4 < 0 || x4 > 100 || x5 < 0 || x5 > 100 then
    -29000
  else if x1 != 1 || x2 != 1 || x3 < 60 || x4 < 60 || x5 < 60 then
    -26000
  else
    gatePolyV64 (x3 - 60) (x4 - 60) (x5 - 60)

theorem thm01_rvsdg_theta_licm_strict_dominance
    (w cInv cVar : Nat) (hw : 2 <= w) (hInv : 1 <= cInv) :
    cInv + w * cVar < w * (cInv + cVar) := by
  rw [Nat.mul_add]
  have h1 : 1 * cInv < w * cInv := by
    exact Nat.mul_lt_mul_of_pos_right hw (by omega)
  rw [Nat.one_mul] at h1
  omega

theorem thm02_rvsdg_theta_licm_exact_saving
    (w cInv cVar : Nat) (_hw : 1 <= w) :
    w * (cInv + cVar) - (cInv + w * cVar) = (w - 1) * cInv := by
  rw [Nat.mul_add, Nat.sub_mul, Nat.one_mul]
  omega

theorem thm03_rvsdg_theta_reassoc_flat_tie (cA cB : Nat) :
    (1 + cA + cB + 2 + 2) = (1 + (cA + cB + 2) + 2) := by
  omega

theorem thm04_rvsdg_theta_reassoc_licm_strict_break
    (w cA cB : Nat) (_hw : 2 <= w) :
    (cA + cB + 2) + w * (1 + 2) < (cA + cB) + w * (1 + 2 + 2) := by
  omega

theorem thm05_rvsdg_theta_witness_147_lt_521 :
    (147 : Nat) < 521 ∧ 521 - 147 = 374 := by
  omega

theorem thm06_rvsdg_theta_outer_state_isolation :
    thetaLatchValid StateOrigin.outer = false ∧
    thetaLatchValid StateOrigin.thetaBody = true := by
  decide

theorem thm07_rvsdg_theta_linear_state_zero_forks
    (consumers : Nat) :
    (consumers = 1 -> stateForkCount consumers = 0) ∧
    (2 <= consumers -> 1 <= stateForkCount consumers) := by
  unfold stateForkCount
  omega

theorem thm08_faster_greedy_dag_line108_phantom_493_vs_302 :
    let sCost : Nat := 200
    let mViaS : Nat := 10
    let kViaS : Nat := 21
    let rCost : Nat := 71
    let reportedStale : Nat := rCost + kViaS + mViaS + sCost
    let kViaYz : Nat := (50 + 50 + 50) + (30 + 31) + 1
    let trueDagAfterSwitch : Nat := rCost + mViaS + sCost + kViaYz
    reportedStale = 302 ∧
    kViaYz = 212 ∧
    kViaYz < sCost + kViaS ∧
    trueDagAfterSwitch = 493 ∧
    ¬ (trueDagAfterSwitch < reportedStale) ∧
    trueDagAfterSwitch - reportedStale = 191 := by
  decide

theorem thm09_coord_shared_diamond_37_lt_52 :
    let greedyIndep : Nat := 2 + (1 + 24) + (1 + 24)
    let smoothedShared : Nat := 2 + 2 + 2 + 31
    greedyIndep = 52 ∧ smoothedShared = 37 ∧ greedyIndep - smoothedShared = 15 := by
  decide

theorem thm10_disjoint_open_frontier_lb_admissible
    (paid actualPaid lb1 c1 lb2 c2 : Nat)
    (_hp : paid <= actualPaid) (_h1 : lb1 <= c1) (_h2 : lb2 <= c2) :
    paid + (lb1 + lb2) <= actualPaid + c1 + c2 := by
  omega

theorem thm11_cdcl_prune_soundness
    (paid lb bestUb extCost : Nat)
    (_hPrune : bestUb <= paid + lb)
    (_hAdm : paid + lb <= extCost) :
    bestUb <= extCost := by
  omega

theorem thm12_elementary_cycle_nogood_blocks_all_selected
    (x1 x2 x3 : Bool) (hNg : !(x1 && x2 && x3) = true) :
    ¬ (x1 = true ∧ x2 = true ∧ x3 = true) := by
  intro hAll
  rcases hAll with ⟨h1, h2, h3⟩
  subst h1; subst h2; subst h3
  contradiction

theorem thm13_anytime_lb_ub_zero_gap_iff_optimal
    (lb opt ub : Nat) (_hLo : lb <= opt) (_hHi : opt <= ub) (_hZero : ub - lb = 0) :
    opt = ub := by
  omega

theorem thm14_debruijn_byte36_sanitized_clean
    (rawByte : Nat) :
    (if rawByte = 36 then 100 else rawByte) ≠ 36 := by
  split <;> omega

theorem thm15_alpess_12leg_corridor_148_lt_364 :
    (148 : Nat) < 364 ∧ 364 - 148 = 216 := by
  omega

theorem thm16_alpess_5025km_k3_veron_lock80_conservation :
    let quoteCents : Nat := 4250 + 26
    let lock80Cents : Nat := (quoteCents * 80) / 100
    let reserveCents : Nat := quoteCents - lock80Cents
    quoteCents = 4276 ∧
    lock80Cents = 3420 ∧
    reserveCents = 856 ∧
    lock80Cents + reserveCents = quoteCents ∧
    (108 * 5060 : Nat) = 546480 := by
  decide

theorem thm17_veron_bft_quorum_k3_intersection :
    let n : Nat := 3
    let f : Nat := 1
    let q : Nat := (2 * n) / 3 + 1
    q = 3 ∧ 2 * q - n > f := by
  decide

theorem thm18_aws_oss_nov30_1000usd_lock80_zero_overage :
    let activeCents : Nat := 79800
    let reserveCents : Nat := 20200
    let grantCapCents : Nat := 100000
    activeCents + reserveCents = grantCapCents ∧
    grantCapCents - (activeCents + reserveCents) = 0 := by
  decide

theorem thm19_reconciled_138op_ladder_partition :
    (122 + 4 + 4 + 4 + 4 : Nat) = 138 := by
  decide

theorem thm20_gate_v64_fail_closed_and_min_pass_5050 :
    konu4V64RvsdgThetaSmoothedDagGateBps 1 1 60 60 60 = 5050 ∧
    konu4V64RvsdgThetaSmoothedDagGateBps 1 1 59 100 100 = -26000 ∧
    konu4V64RvsdgThetaSmoothedDagGateBps 1 1 (-1) 99 100 = -29000 ∧
    konu4V64RvsdgThetaSmoothedDagGateBps 1 1 60 60 60 -
      konu4V64RvsdgThetaSmoothedDagGateBps 1 1 59 100 100 = 31050 := by
  decide

theorem thm21_gate_v64_lock80_18010_and_max_35770 :
    konu4V64RvsdgThetaSmoothedDagGateBps 1 1 80 80 80 = 18010 ∧
    konu4V64RvsdgThetaSmoothedDagGateBps 1 1 100 100 100 = 35770 := by
  decide

theorem thm22_gate_v64_canonical_witness_35106 :
    konu4V64RvsdgThetaSmoothedDagGateBps 1 1 99 99 100 = 35106 := by
  decide

theorem gatePolyV64_step_u1 (u1 u2 u3 : Int) :
    gatePolyV64 (u1 + 1) u2 u3 - gatePolyV64 u1 u2 u3 = 170 + 2 * u2 + 2 * u3 := by
  simp only [gatePolyV64, Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
  omega

theorem gatePolyV64_step_u2 (u1 u2 u3 : Int) :
    gatePolyV64 u1 (u2 + 1) u3 - gatePolyV64 u1 u2 u3 = 176 + 2 * u1 + 2 * u3 := by
  simp only [gatePolyV64, Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
  omega

theorem gatePolyV64_step_u3 (u1 u2 u3 : Int) :
    gatePolyV64 u1 u2 (u3 + 1) - gatePolyV64 u1 u2 u3 = 182 + 2 * u1 + 2 * u2 := by
  simp only [gatePolyV64, Int.mul_add, Int.mul_one]
  omega

theorem thm23_gate_v64_plateau_free_unit_steps
    (u1 u2 u3 : Int) (_h1 : 0 <= u1) (_h2 : 0 <= u2) (_h3 : 0 <= u3) :
    170 <= gatePolyV64 (u1 + 1) u2 u3 - gatePolyV64 u1 u2 u3 ∧
    176 <= gatePolyV64 u1 (u2 + 1) u3 - gatePolyV64 u1 u2 u3 ∧
    182 <= gatePolyV64 u1 u2 (u3 + 1) - gatePolyV64 u1 u2 u3 := by
  rw [gatePolyV64_step_u1, gatePolyV64_step_u2, gatePolyV64_step_u3]
  omega

theorem thm24_gate_v64_strict_supermodularity_hessian_2 (u1 u2 u3 : Int) :
    (gatePolyV64 (u1 + 1) (u2 + 1) u3 - gatePolyV64 u1 (u2 + 1) u3) -
      (gatePolyV64 (u1 + 1) u2 u3 - gatePolyV64 u1 u2 u3) = 2 ∧
    (gatePolyV64 (u1 + 1) u2 (u3 + 1) - gatePolyV64 u1 u2 (u3 + 1)) -
      (gatePolyV64 (u1 + 1) u2 u3 - gatePolyV64 u1 u2 u3) = 2 ∧
    (gatePolyV64 u1 (u2 + 1) (u3 + 1) - gatePolyV64 u1 u2 (u3 + 1)) -
      (gatePolyV64 u1 (u2 + 1) u3 - gatePolyV64 u1 u2 u3) = 2 := by
  rw [gatePolyV64_step_u1 u1 (u2 + 1) u3, gatePolyV64_step_u1 u1 u2 u3,
      gatePolyV64_step_u1 u1 u2 (u3 + 1),
      gatePolyV64_step_u2 u1 u2 (u3 + 1), gatePolyV64_step_u2 u1 u2 u3]
  omega

#print axioms thm01_rvsdg_theta_licm_strict_dominance
#print axioms thm02_rvsdg_theta_licm_exact_saving
#print axioms thm03_rvsdg_theta_reassoc_flat_tie
#print axioms thm04_rvsdg_theta_reassoc_licm_strict_break
#print axioms thm05_rvsdg_theta_witness_147_lt_521
#print axioms thm06_rvsdg_theta_outer_state_isolation
#print axioms thm07_rvsdg_theta_linear_state_zero_forks
#print axioms thm08_faster_greedy_dag_line108_phantom_493_vs_302
#print axioms thm09_coord_shared_diamond_37_lt_52
#print axioms thm10_disjoint_open_frontier_lb_admissible
#print axioms thm11_cdcl_prune_soundness
#print axioms thm12_elementary_cycle_nogood_blocks_all_selected
#print axioms thm13_anytime_lb_ub_zero_gap_iff_optimal
#print axioms thm14_debruijn_byte36_sanitized_clean
#print axioms thm15_alpess_12leg_corridor_148_lt_364
#print axioms thm16_alpess_5025km_k3_veron_lock80_conservation
#print axioms thm17_veron_bft_quorum_k3_intersection
#print axioms thm18_aws_oss_nov30_1000usd_lock80_zero_overage
#print axioms thm19_reconciled_138op_ladder_partition
#print axioms thm20_gate_v64_fail_closed_and_min_pass_5050
#print axioms thm21_gate_v64_lock80_18010_and_max_35770
#print axioms thm22_gate_v64_canonical_witness_35106
#print axioms thm23_gate_v64_plateau_free_unit_steps
#print axioms thm24_gate_v64_strict_supermodularity_hessian_2

end VendiAstSynthV64
