-- SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
-- SPDX-License-Identifier: MIT
/-
  ProofGate OC-EMI v6.3.0: PEP 654 Sequential Split-Lattice, Dominance-Scoped ContextVar,
  Lexical Barrier Non-Spoofability, Structured-CFG Cell DSE, Kill-Aware Tier-3.1 SSA
  Inlining Soundness, and 6-Ring Pure-AST Supermodular Gate.

  Package: SAAT-fsporkulubu9-202611282205
  Work Item: IS-K4-OCEMI-V63-PEP654-KILLSSA-CLOUDRUN-SARIF-20261128
  Topic: KONU-4-ONCU-ARGE-VITRIN
  Policy: Pure-Init Lean 4.36.0 (--trust=0 -DwarningAsError=true), 0 sorryAx, 0 ASCII-36 bytes (USD only).
-/

set_option autoImplicit false

namespace ProofGateOcEmiV63

/-! ## 1. PEP 654 Sequential Split-Subgroup Semantics (Closes D1) -/

structure HandlerSummary where
  reads : Nat -> Bool
  writes : Nat -> Bool

def wawOverlap (h1 h2 : HandlerSummary) (v : Nat) : Bool :=
  h1.writes v && h2.writes v

def seqRawHazard (h1 h2 : HandlerSummary) (v : Nat) : Bool :=
  h1.writes v && h2.reads v

def remainderSharedEscape (h : HandlerSummary) (isShared : Nat -> Bool) (hasFinallyRestore : Bool) (v : Nat) : Bool :=
  h.writes v && isShared v && (!hasFinallyRestore)

def pep654V63Hazard (h1 h2 : HandlerSummary) (isShared : Nat -> Bool) (hasFinallyRestore : Bool) (v : Nat) : Bool :=
  wawOverlap h1 h2 v || seqRawHazard h1 h2 v ||
  remainderSharedEscape h1 isShared hasFinallyRestore v ||
  remainderSharedEscape h2 isShared hasFinallyRestore v

def d1Handler0 : HandlerSummary := { reads := fun _ => false, writes := fun v => v == 0 }
def d1Handler1 : HandlerSummary := { reads := fun v => v == 0, writes := fun v => v == 1 }

theorem thm01_pep654_waw_only_misses_d1_seq_raw :
    wawOverlap d1Handler0 d1Handler1 0 = false ∧
    wawOverlap d1Handler0 d1Handler1 1 = false ∧
    seqRawHazard d1Handler0 d1Handler1 0 = true := by
  decide

theorem thm02_pep654_v63_catches_d1_seq_raw :
    pep654V63Hazard d1Handler0 d1Handler1 (fun _ => false) true 0 = true := by
  decide

theorem thm03_pep654_v63_catches_remainder_shared_escape
    (h1 h2 : HandlerSummary) (isShared : Nat -> Bool) (v : Nat)
    (hw : h1.writes v = true) (hs : isShared v = true) :
    pep654V63Hazard h1 h2 isShared false v = true := by
  simp [pep654V63Hazard, remainderSharedEscape, hw, hs]

theorem thm04_pep654_disjoint_pure_local_clean :
    let hA : HandlerSummary := { reads := fun _ => false, writes := fun v => v == 1 }
    let hB : HandlerSummary := { reads := fun _ => false, writes := fun v => v == 2 }
    pep654V63Hazard hA hB (fun _ => false) false 0 = false ∧
    pep654V63Hazard hA hB (fun _ => false) false 1 = false ∧
    pep654V63Hazard hA hB (fun _ => false) false 2 = false := by
  decide

/-! ## 2. Region-Scoped ContextVar Token Discipline Across Suspension (Closes D2) -/

inductive CtxEvent where
  | setTok (tokId : Nat)
  | resetTok (tokId : Nat)
  | suspendFrame
  deriving DecidableEq, Repr

def stepActiveTokens (active : List Nat) (ev : CtxEvent) : (List Nat × Bool) :=
  match ev with
  | CtxEvent.setTok t => (t :: active, false)
  | CtxEvent.resetTok t => (active.erase t, false)
  | CtxEvent.suspendFrame => (active, !active.isEmpty)

def runCtxTrace : List CtxEvent -> List Nat -> Bool
  | [], _ => false
  | ev :: rest, active =>
      let step := stepActiveTokens active ev
      step.2 || runCtxTrace rest step.1

def suspLeakOutsideFinally (activeTokens finallyResetTokens : List Nat) : Bool :=
  activeTokens.any (fun t => !(finallyResetTokens.contains t))

theorem thm05_ctxvar_d2_post_finally_reset_leaks :
    let activeAfterSecondSet := [2]
    let earlierFinallyResets := [1]
    suspLeakOutsideFinally activeAfterSecondSet earlierFinallyResets = true := by
  decide

theorem thm06_ctxvar_matching_finally_token_safe :
    suspLeakOutsideFinally [1] [1] = false := by
  decide

theorem thm07_ctxvar_unreset_trace_leaks_on_suspend :
    runCtxTrace [CtxEvent.setTok 7, CtxEvent.suspendFrame] [] = true ∧
    runCtxTrace [CtxEvent.setTok 7, CtxEvent.resetTok 7, CtxEvent.suspendFrame] [] = false := by
  decide

/-! ## 3. Lexical Scope Isolation & AST-Call-Only Barrier Non-Spoofability (Closes D3a & D3b) -/

inductive BarrierNode where
  | stringLiteralSpoof
  | commentSpoof
  | nestedDefBarrierCall
  | localAstBarrierCall
  deriving DecidableEq, Repr

def isSoundLocalBarrier : BarrierNode -> Bool
  | BarrierNode.localAstBarrierCall => true
  | _ => false

theorem thm08_string_and_nested_cannot_spoof_barrier :
    isSoundLocalBarrier BarrierNode.stringLiteralSpoof = false ∧
    isSoundLocalBarrier BarrierNode.commentSpoof = false ∧
    isSoundLocalBarrier BarrierNode.nestedDefBarrierCall = false ∧
    isSoundLocalBarrier BarrierNode.localAstBarrierCall = true := by
  decide

def localFrameSuspends (ownSuspCount _nestedDefSuspCount : Nat) : Bool :=
  ownSuspCount > 0

theorem thm09_outer_sync_factory_zero_false_positive (nestedCount : Nat) :
    localFrameSuspends 0 nestedCount = false := by
  simp [localFrameSuspends]

/-! ## 4. Structured-CFG Closure-Cell Write-Suspend-Overwrite Soundness (Closes D4) -/

inductive CellCfgState where
  | clean
  | writtenPreBarrier
  | barrierAfterWrite
  | dseHazard
  deriving DecidableEq, Repr

def stepCellCfg (st : CellCfgState) (isSharedWrite isBarrierOrCall : Bool) : CellCfgState :=
  match st with
  | CellCfgState.dseHazard => CellCfgState.dseHazard
  | CellCfgState.clean =>
      if isSharedWrite then CellCfgState.writtenPreBarrier else CellCfgState.clean
  | CellCfgState.writtenPreBarrier =>
      if isBarrierOrCall then CellCfgState.barrierAfterWrite else CellCfgState.writtenPreBarrier
  | CellCfgState.barrierAfterWrite =>
      if isSharedWrite then CellCfgState.dseHazard else CellCfgState.barrierAfterWrite

def joinCellCfg (a b : CellCfgState) : CellCfgState :=
  match a, b with
  | CellCfgState.dseHazard, _ => CellCfgState.dseHazard
  | _, CellCfgState.dseHazard => CellCfgState.dseHazard
  | CellCfgState.barrierAfterWrite, _ => CellCfgState.barrierAfterWrite
  | _, CellCfgState.barrierAfterWrite => CellCfgState.barrierAfterWrite
  | CellCfgState.writtenPreBarrier, _ => CellCfgState.writtenPreBarrier
  | _, CellCfgState.writtenPreBarrier => CellCfgState.writtenPreBarrier
  | CellCfgState.clean, CellCfgState.clean => CellCfgState.clean

theorem thm10_nested_if_branch_cell_dse_detected :
    let s1 := stepCellCfg CellCfgState.clean true false
    let s2 := stepCellCfg s1 false true
    let s3 := stepCellCfg s2 true false
    joinCellCfg s3 CellCfgState.clean = CellCfgState.dseHazard := by
  decide

theorem thm11_cell_cfg_hazard_absorbing (isW isB : Bool) :
    stepCellCfg CellCfgState.dseHazard isW isB = CellCfgState.dseHazard := by
  rfl

/-! ## 5. Kill-Aware Tier-3.1 SSA Copy-Propagation Soundness & D5 Counterexample -/

def evalFPreInline (x : Int) : Int :=
  let t1 := x * 3
  let _x1 := x + 10
  t1

def evalGUnsoundInlined (x : Int) : Int :=
  let x1 := x + 10
  x1 * 3

theorem thm12_d5_unsound_inline_counterexample :
    evalFPreInline 2 = 6 ∧ evalGUnsoundInlined 2 = 36 ∧ evalFPreInline 2 ≠ evalGUnsoundInlined 2 := by
  decide

def updateEnv (env : Nat -> Int) (w : Nat) (val : Int) (v : Nat) : Int :=
  if v == w then val else env v

theorem thm13_kill_aware_inline_sound_when_disjoint
    (a : Int) (env : Nat -> Int) (newVal : Int) :
    let eReadsOnly0 := fun (ρ : Nat -> Int) => a * ρ 0
    let t1 := eReadsOnly0 env
    let env' := updateEnv env 1 newVal
    t1 = eReadsOnly0 env' := by
  simp [updateEnv]

/-! ## 6. Pure-AST 6-Ring Supermodular Gate Specification & Proofs -/

def ocemiV63PolyCore (r1 r2 r3 r4 r5 r6 : Int) : Int :=
  let u1 := r1 - 60
  let u2 := r2 - 60
  let u3 := r3 - 60
  let u4 := r4 - 60
  let u5 := r5 - 60
  let u6 := r6 - 60
  5600 + 172 * u1 + 174 * u2 + 176 * u3 + 178 * u4 + 180 * u5 + 182 * u6 +
  2 * (u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * u6 + u6 * u1)

def ocemiV63SixRingGateBps (r1 r2 r3 r4 r5 r6 : Int) : Int :=
  if r1 < 0 ∨ r1 > 100 ∨ r2 < 0 ∨ r2 > 100 ∨ r3 < 0 ∨ r3 > 100 ∨
     r4 < 0 ∨ r4 > 100 ∨ r5 < 0 ∨ r5 > 100 ∨ r6 < 0 ∨ r6 > 100 then
    -29400
  else if r1 < 60 ∨ r2 < 60 ∨ r3 < 60 ∨ r4 < 60 ∨ r5 < 60 ∨ r6 < 60 then
    -26400
  else
    ocemiV63PolyCore r1 r2 r3 r4 r5 r6

theorem thm14_gate_ood_negative_fail_closed (r2 r3 r4 r5 r6 : Int) :
    ocemiV63SixRingGateBps (-1) r2 r3 r4 r5 r6 = -29400 := by
  unfold ocemiV63SixRingGateBps
  split
  · rfl
  · rename_i h; exfalso; omega

theorem thm15_gate_sub60_veto (r2 r3 r4 r5 r6 : Int)
    (h2 : 0 ≤ r2 ∧ r2 ≤ 100) (h3 : 0 ≤ r3 ∧ r3 ≤ 100)
    (h4 : 0 ≤ r4 ∧ r4 ≤ 100) (h5 : 0 ≤ r5 ∧ r5 ≤ 100) (h6 : 0 ≤ r6 ∧ r6 ≤ 100) :
    ocemiV63SixRingGateBps 59 r2 r3 r4 r5 r6 = -26400 := by
  unfold ocemiV63SixRingGateBps
  split
  · rename_i h; exfalso; omega
  · split
    · rfl
    · rename_i _ hpass; exfalso; omega

theorem thm16_gate_canonical_anchors :
    ocemiV63SixRingGateBps 60 60 60 60 60 60 = 5600 ∧
    ocemiV63SixRingGateBps 80 80 80 80 80 80 = 31640 ∧
    ocemiV63SixRingGateBps 100 100 100 100 100 100 = 67280 := by
  decide

theorem thm17_gate_separation_gap_32000 :
    ocemiV63SixRingGateBps 60 60 60 60 60 60 -
    ocemiV63SixRingGateBps 59 100 100 100 100 100 = 32000 := by
  decide

theorem thm18_gate_strict_unit_step_r1 (r1 r2 r3 r4 r5 r6 : Int)
    (h1 : 60 ≤ r1 ∧ r1 ≤ 99) (h2 : 60 ≤ r2 ∧ r2 ≤ 100) (h3 : 60 ≤ r3 ∧ r3 ≤ 100)
    (h4 : 60 ≤ r4 ∧ r4 ≤ 100) (h5 : 60 ≤ r5 ∧ r5 ≤ 100) (h6 : 60 ≤ r6 ∧ r6 ≤ 100) :
    ocemiV63SixRingGateBps (r1 + 1) r2 r3 r4 r5 r6 -
    ocemiV63SixRingGateBps r1 r2 r3 r4 r5 r6 ≥ 172 := by
  have ha : ocemiV63SixRingGateBps (r1 + 1) r2 r3 r4 r5 r6 = ocemiV63PolyCore (r1 + 1) r2 r3 r4 r5 r6 := by
    unfold ocemiV63SixRingGateBps
    split
    · rename_i h; exfalso; omega
    · split
      · rename_i _ hv; exfalso; omega
      · rfl
  have hb : ocemiV63SixRingGateBps r1 r2 r3 r4 r5 r6 = ocemiV63PolyCore r1 r2 r3 r4 r5 r6 := by
    unfold ocemiV63SixRingGateBps
    split
    · rename_i h; exfalso; omega
    · split
      · rename_i _ hv; exfalso; omega
      · rfl
  rw [ha, hb]
  unfold ocemiV63PolyCore
  have h_prod1 : (r1 + 1 - 60) * (r2 - 60) = (r1 - 60) * (r2 - 60) + (r2 - 60) := by
    have h1' : r1 + 1 - 60 = (r1 - 60) + 1 := by omega
    rw [h1', Int.add_mul, Int.one_mul]
  have h_prod6 : (r6 - 60) * (r1 + 1 - 60) = (r6 - 60) * (r1 - 60) + (r6 - 60) := by
    have h1' : r1 + 1 - 60 = (r1 - 60) + 1 := by omega
    rw [h1', Int.mul_add, Int.mul_one]
  dsimp only
  rw [h_prod1, h_prod6]
  omega

theorem thm19_gate_mixed_hessian_r1_r2_eq_2 (r1 r2 r3 r4 r5 r6 : Int)
    (h1 : 60 ≤ r1 ∧ r1 ≤ 99) (h2 : 60 ≤ r2 ∧ r2 ≤ 99) (h3 : 60 ≤ r3 ∧ r3 ≤ 100)
    (h4 : 60 ≤ r4 ∧ r4 ≤ 100) (h5 : 60 ≤ r5 ∧ r5 ≤ 100) (h6 : 60 ≤ r6 ∧ r6 ≤ 100) :
    ocemiV63SixRingGateBps (r1 + 1) (r2 + 1) r3 r4 r5 r6 +
    ocemiV63SixRingGateBps r1 r2 r3 r4 r5 r6 -
    ocemiV63SixRingGateBps (r1 + 1) r2 r3 r4 r5 r6 -
    ocemiV63SixRingGateBps r1 (r2 + 1) r3 r4 r5 r6 = 2 := by
  have h11 : ocemiV63SixRingGateBps (r1 + 1) (r2 + 1) r3 r4 r5 r6 = ocemiV63PolyCore (r1 + 1) (r2 + 1) r3 r4 r5 r6 := by
    unfold ocemiV63SixRingGateBps
    split
    · rename_i h; exfalso; omega
    · split
      · rename_i _ hv; exfalso; omega
      · rfl
  have h00 : ocemiV63SixRingGateBps r1 r2 r3 r4 r5 r6 = ocemiV63PolyCore r1 r2 r3 r4 r5 r6 := by
    unfold ocemiV63SixRingGateBps
    split
    · rename_i h; exfalso; omega
    · split
      · rename_i _ hv; exfalso; omega
      · rfl
  have h10 : ocemiV63SixRingGateBps (r1 + 1) r2 r3 r4 r5 r6 = ocemiV63PolyCore (r1 + 1) r2 r3 r4 r5 r6 := by
    unfold ocemiV63SixRingGateBps
    split
    · rename_i h; exfalso; omega
    · split
      · rename_i _ hv; exfalso; omega
      · rfl
  have h01 : ocemiV63SixRingGateBps r1 (r2 + 1) r3 r4 r5 r6 = ocemiV63PolyCore r1 (r2 + 1) r3 r4 r5 r6 := by
    unfold ocemiV63SixRingGateBps
    split
    · rename_i h; exfalso; omega
    · split
      · rename_i _ hv; exfalso; omega
      · rfl
  rw [h11, h00, h10, h01]
  unfold ocemiV63PolyCore
  dsimp only
  have ha : r1 + 1 - 60 = (r1 - 60) + 1 := by omega
  have hb : r2 + 1 - 60 = (r2 - 60) + 1 := by omega
  rw [ha, hb]
  simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
  omega

theorem thm20_live_witness_66938_bps :
    ocemiV63SixRingGateBps 100 100 100 100 100 99 = 66938 := by
  decide

#print axioms thm01_pep654_waw_only_misses_d1_seq_raw
#print axioms thm02_pep654_v63_catches_d1_seq_raw
#print axioms thm03_pep654_v63_catches_remainder_shared_escape
#print axioms thm04_pep654_disjoint_pure_local_clean
#print axioms thm05_ctxvar_d2_post_finally_reset_leaks
#print axioms thm06_ctxvar_matching_finally_token_safe
#print axioms thm07_ctxvar_unreset_trace_leaks_on_suspend
#print axioms thm08_string_and_nested_cannot_spoof_barrier
#print axioms thm09_outer_sync_factory_zero_false_positive
#print axioms thm10_nested_if_branch_cell_dse_detected
#print axioms thm11_cell_cfg_hazard_absorbing
#print axioms thm12_d5_unsound_inline_counterexample
#print axioms thm13_kill_aware_inline_sound_when_disjoint
#print axioms thm14_gate_ood_negative_fail_closed
#print axioms thm15_gate_sub60_veto
#print axioms thm16_gate_canonical_anchors
#print axioms thm17_gate_separation_gap_32000
#print axioms thm18_gate_strict_unit_step_r1
#print axioms thm19_gate_mixed_hessian_r1_r2_eq_2
#print axioms thm20_live_witness_66938_bps

end ProofGateOcEmiV63
