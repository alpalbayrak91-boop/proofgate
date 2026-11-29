-- SPDX-FileCopyrightText: 2026 AlpLab Research
-- SPDX-License-Identifier: MIT
-- ProofGate CI v2.2: Certified .olean Cache, Live leanchecker Replay, StatementPin & Vendi Soundness
-- Task: IS-AGUGILO-BDFA5E | Topic: KONU-4-ONCU-ARGE-VITRIN
-- Pure Lean 4.36.0 Core (22 public theorems, zero non-standard axioms, --trust=0 -DwarningAsError=true)

set_option autoImplicit false
set_option warningAsError true

namespace ProofGatePg34CiV2Soundness

-- ============================================================================
-- SECTION 1: Certified .olean Cache Key & Linker/Thread Env Hygiene
-- ============================================================================

def cacheKeyValid
    (toolchainNonEmpty abiNonEmpty manifestHex64 lakefileHex64 frameworkHex64 binsHex64 : Bool) : Bool :=
  toolchainNonEmpty && abiNonEmpty && manifestHex64 && lakefileHex64 && frameworkHex64 && binsHex64

theorem cacheKeyValid_iff_all_components
    (tc abi man lf fw bins : Bool) :
    cacheKeyValid tc abi man lf fw bins = true ↔
      (tc = true ∧ abi = true ∧ man = true ∧ lf = true ∧ fw = true ∧ bins = true) := by
  cases tc <;> cases abi <;> cases man <;> cases lf <;> cases fw <;> cases bins <;>
    simp [cacheKeyValid]

def semanticEnvFingerprint (leanPathHash ldPreloadHash numThreads : Nat) : Nat × Nat :=
  let _ := numThreads
  (leanPathHash, ldPreloadHash)

theorem threads_env_invariant (leanPathHash ldPreloadHash t1 t2 : Nat) :
    semanticEnvFingerprint leanPathHash ldPreloadHash t1 =
      semanticEnvFingerprint leanPathHash ldPreloadHash t2 := rfl

theorem linker_preload_invalidates_cache
    (leanPathHash p1 p2 t : Nat) (hne : p1 ≠ p2) :
    semanticEnvFingerprint leanPathHash p1 t ≠ semanticEnvFingerprint leanPathHash p2 t := by
  intro heq
  injection heq with _ hp
  exact hne hp

-- ============================================================================
-- SECTION 2: CI Invocation Mode Guard (lake env lean, --trust, -D bypasses)
-- ============================================================================

def ciInvocationSafe
    (isLakeEnvLean upstreamDirty : Bool)
    (trustLevel : Nat)
    (skipKernelTc waeDisabled shellWrapper : Bool) : Bool :=
  (!(isLakeEnvLean && upstreamDirty))
  && decide (trustLevel = 0)
  && (!skipKernelTc)
  && (!waeDisabled)
  && (!shellWrapper)

theorem dirty_lake_env_lean_rejected
    (trustLevel : Nat) (skipTc waeOff shWrap : Bool) :
    ciInvocationSafe true true trustLevel skipTc waeOff shWrap = false := rfl

theorem unsafe_trust_nonzero_rejected
    (isEnv dirty : Bool) (trustLevel : Nat) (skipTc waeOff shWrap : Bool)
    (ht : trustLevel > 0) :
    ciInvocationSafe isEnv dirty trustLevel skipTc waeOff shWrap = false := by
  have hne : ¬ (trustLevel = 0) := by omega
  cases isEnv <;> cases dirty <;> simp [ciInvocationSafe, hne]

theorem unsafe_skip_kernel_tc_rejected
    (isEnv dirty : Bool) (trustLevel : Nat) (waeOff shWrap : Bool) :
    ciInvocationSafe isEnv dirty trustLevel true waeOff shWrap = false := by
  cases isEnv <;> cases dirty <;> simp [ciInvocationSafe]

-- ============================================================================
-- SECTION 3: Import-Closed Restorable Set, Cycle/Miss Cascade & TOCTOU Guard
-- ============================================================================

def restorableCountOnGate (cacheKeyMatch hasCycle : Bool) (validClosedCount : Nat) : Nat :=
  if (!cacheKeyMatch) || hasCycle then 0 else validClosedCount

def mustReplayCountOnGate (cacheKeyMatch hasCycle : Bool) (validClosedCount totalModules : Nat) : Nat :=
  totalModules - restorableCountOnGate cacheKeyMatch hasCycle validClosedCount

theorem import_cycle_forces_zero_restorable (cacheKeyMatch : Bool) (validClosedCount : Nat) :
    restorableCountOnGate cacheKeyMatch true validClosedCount = 0 := by
  cases cacheKeyMatch <;> rfl

theorem cache_miss_forces_full_replay (hasCycle : Bool) (validClosedCount totalModules : Nat) :
    mustReplayCountOnGate false hasCycle validClosedCount totalModules = totalModules := by
  simp [mustReplayCountOnGate, restorableCountOnGate]

theorem restorable_replay_partition_conservation
    (cacheKeyMatch hasCycle : Bool) (validClosedCount totalModules : Nat)
    (hle : validClosedCount ≤ totalModules) :
    restorableCountOnGate cacheKeyMatch hasCycle validClosedCount +
      mustReplayCountOnGate cacheKeyMatch hasCycle validClosedCount totalModules = totalModules := by
  unfold mustReplayCountOnGate restorableCountOnGate
  cases cacheKeyMatch <;> cases hasCycle <;> simp <;> omega

def moduleRestorable
    (depRestorable srcMatch oleanMatch extractedChanged isExtractedDep toctouMutated : Bool) : Bool :=
  depRestorable && srcMatch && oleanMatch && (!(extractedChanged && isExtractedDep)) && (!toctouMutated)

theorem transitive_dep_dirty_excludes_downstream
    (srcMatch oleanMatch extChg isExt toctou : Bool) :
    moduleRestorable false srcMatch oleanMatch extChg isExt toctou = false := rfl

theorem extracted_change_forces_dependent_replay
    (depRest srcMatch oleanMatch toctou : Bool) :
    moduleRestorable depRest srcMatch oleanMatch true true toctou = false := by
  cases depRest <;> cases srcMatch <;> cases oleanMatch <;> cases toctou <;> rfl

def oleanReplayAndToctouAccepts
    (preOleanSha postOleanSha : Nat) (leanRc leancheckerRc : Nat) : Bool :=
  decide (preOleanSha = postOleanSha) && decide (leanRc = 0) && decide (leancheckerRc = 0)

theorem toctou_olean_mutation_rejected
    (preSha postSha leanRc lcRc : Nat) (hne : preSha ≠ postSha) :
    oleanReplayAndToctouAccepts preSha postSha leanRc lcRc = false := by
  simp [oleanReplayAndToctouAccepts, hne]

-- ============================================================================
-- SECTION 4: Kernel Definitional StatementPin & KONU-4 Vendi Anti-Inflation
-- ============================================================================

def statementPinAccepts
    (kernelDefEq cleanStandardAxioms : Bool) (pinLeanRc leancheckerRc : Nat) : Bool :=
  kernelDefEq && cleanStandardAxioms && decide (pinLeanRc = 0) && decide (leancheckerRc = 0)

theorem statement_pin_accepts_iff
    (kernelDefEq cleanStandardAxioms : Bool) (pinLeanRc leancheckerRc : Nat) :
    statementPinAccepts kernelDefEq cleanStandardAxioms pinLeanRc leancheckerRc = true ↔
      (kernelDefEq = true ∧ cleanStandardAxioms = true ∧ pinLeanRc = 0 ∧ leancheckerRc = 0) := by
  cases kernelDefEq <;> cases cleanStandardAxioms <;> simp [statementPinAccepts]

theorem vendi_dedup_strictly_shrinks_on_clone
    (poolSize cloneCount : Nat) (hle : cloneCount ≤ poolSize) (hpos : cloneCount > 0) :
    poolSize - cloneCount < poolSize := by
  omega

-- ============================================================================
-- SECTION 5: 6-Ring Pure-AST Supermodular Certification Gate (bps)
-- ============================================================================

def pg34CiV2GateBps (r0 r1 r2 r3 r4 r5 : Int) : Int :=
  if r0 < 0 ∨ r0 > 100 ∨ r1 < 0 ∨ r1 > 100 ∨ r2 < 0 ∨ r2 > 100 ∨
     r3 < 0 ∨ r3 > 100 ∨ r4 < 0 ∨ r4 > 100 ∨ r5 < 0 ∨ r5 > 100 then
    -30000
  else if r0 < 60 ∨ r1 < 60 ∨ r2 < 60 ∨ r3 < 60 ∨ r4 < 60 ∨ r5 < 60 then
    -27000
  else
    let d0 := r0 - 60
    let d1 := r1 - 60
    let d2 := r2 - 60
    let d3 := r3 - 60
    let d4 := r4 - 60
    let d5 := r5 - 60
    5600 + 172 * (d0 + d1 + d2 + d3 + d4 + d5) +
      2 * (d0 * d1 + d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d0)

theorem pg34CiV2GateBps_ood_low_r0 (r0 r1 r2 r3 r4 r5 : Int) (h : r0 < 0) :
    pg34CiV2GateBps r0 r1 r2 r3 r4 r5 = -30000 := by
  unfold pg34CiV2GateBps
  split
  · rfl
  · rename_i hnot
    exact False.elim (hnot (Or.inl h))

theorem pg34CiV2GateBps_sub60_r0
    (r0 r1 r2 r3 r4 r5 : Int)
    (h0 : 0 ≤ r0) (h59 : r0 < 60)
    (h1a : 0 ≤ r1) (h1b : r1 ≤ 100)
    (h2a : 0 ≤ r2) (h2b : r2 ≤ 100)
    (h3a : 0 ≤ r3) (h3b : r3 ≤ 100)
    (h4a : 0 ≤ r4) (h4b : r4 ≤ 100)
    (h5a : 0 ≤ r5) (h5b : r5 ≤ 100) :
    pg34CiV2GateBps r0 r1 r2 r3 r4 r5 = -27000 := by
  unfold pg34CiV2GateBps
  split
  · omega
  · split
    · rfl
    · omega

theorem pg34CiV2GateBps_anchors :
    pg34CiV2GateBps 60 60 60 60 60 60 = 5600 ∧
    pg34CiV2GateBps 80 80 80 80 80 80 = 31040 ∧
    pg34CiV2GateBps 100 100 100 100 100 100 = 66080 ∧
    pg34CiV2GateBps 59 100 100 100 100 100 = -27000 ∧
    pg34CiV2GateBps 101 100 100 100 100 100 = -30000 := by
  unfold pg34CiV2GateBps
  decide

theorem pg34CiV2GateBps_separation_cliff :
    pg34CiV2GateBps 60 60 60 60 60 60 - pg34CiV2GateBps 59 100 100 100 100 100 = 32600 := by
  unfold pg34CiV2GateBps
  decide

private theorem pg34Gate_in_band (r0 r1 r2 r3 r4 r5 : Int)
    (h0a : 60 ≤ r0) (h0b : r0 ≤ 100)
    (h1a : 60 ≤ r1) (h1b : r1 ≤ 100)
    (h2a : 60 ≤ r2) (h2b : r2 ≤ 100)
    (h3a : 60 ≤ r3) (h3b : r3 ≤ 100)
    (h4a : 60 ≤ r4) (h4b : r4 ≤ 100)
    (h5a : 60 ≤ r5) (h5b : r5 ≤ 100) :
    pg34CiV2GateBps r0 r1 r2 r3 r4 r5 =
      5600 + 172 * ((r0 - 60) + (r1 - 60) + (r2 - 60) + (r3 - 60) + (r4 - 60) + (r5 - 60)) +
        2 * ((r0 - 60) * (r1 - 60) + (r1 - 60) * (r2 - 60) + (r2 - 60) * (r3 - 60) +
             (r3 - 60) * (r4 - 60) + (r4 - 60) * (r5 - 60) + (r5 - 60) * (r0 - 60)) := by
  unfold pg34CiV2GateBps
  split
  · omega
  · split
    · omega
    · rfl

private theorem int_add_one_mul (a b : Int) : (a + 1) * b = a * b + b := by
  rw [Int.add_mul, Int.one_mul]

private theorem int_mul_add_one (a b : Int) : a * (b + 1) = a * b + a := by
  rw [Int.mul_add, Int.mul_one]

private theorem int_add_one_mul_add_one (a b : Int) : (a + 1) * (b + 1) = a * b + a + b + 1 := by
  rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_one]
  omega

theorem pg34CiV2GateBps_strict_unit_step_r0
    (r0 r1 r2 r3 r4 r5 : Int)
    (h0a : 60 ≤ r0) (h0b : r0 ≤ 99)
    (h1a : 60 ≤ r1) (h1b : r1 ≤ 100)
    (h2a : 60 ≤ r2) (h2b : r2 ≤ 100)
    (h3a : 60 ≤ r3) (h3b : r3 ≤ 100)
    (h4a : 60 ≤ r4) (h4b : r4 ≤ 100)
    (h5a : 60 ≤ r5) (h5b : r5 ≤ 100) :
    pg34CiV2GateBps (r0 + 1) r1 r2 r3 r4 r5 - pg34CiV2GateBps r0 r1 r2 r3 r4 r5 ≥ 172 := by
  have hb1 := pg34Gate_in_band (r0 + 1) r1 r2 r3 r4 r5 (by omega) (by omega) h1a h1b h2a h2b h3a h3b h4a h4b h5a h5b
  have hb0 := pg34Gate_in_band r0 r1 r2 r3 r4 r5 h0a (by omega) h1a h1b h2a h2b h3a h3b h4a h4b h5a h5b
  rw [hb1, hb0]
  have hs0 : r0 + 1 - 60 = (r0 - 60) + 1 := by omega
  rw [hs0, int_add_one_mul (r0 - 60) (r1 - 60), int_mul_add_one (r5 - 60) (r0 - 60)]
  omega

theorem pg34CiV2GateBps_hessian_01_eq_2
    (r0 r1 r2 r3 r4 r5 : Int)
    (h0a : 60 ≤ r0) (h0b : r0 ≤ 99)
    (h1a : 60 ≤ r1) (h1b : r1 ≤ 99)
    (h2a : 60 ≤ r2) (h2b : r2 ≤ 100)
    (h3a : 60 ≤ r3) (h3b : r3 ≤ 100)
    (h4a : 60 ≤ r4) (h4b : r4 ≤ 100)
    (h5a : 60 ≤ r5) (h5b : r5 ≤ 100) :
    pg34CiV2GateBps (r0 + 1) (r1 + 1) r2 r3 r4 r5 -
      pg34CiV2GateBps (r0 + 1) r1 r2 r3 r4 r5 -
      pg34CiV2GateBps r0 (r1 + 1) r2 r3 r4 r5 +
      pg34CiV2GateBps r0 r1 r2 r3 r4 r5 = 2 := by
  have h11 := pg34Gate_in_band (r0 + 1) (r1 + 1) r2 r3 r4 r5 (by omega) (by omega) (by omega) (by omega) h2a h2b h3a h3b h4a h4b h5a h5b
  have h10 := pg34Gate_in_band (r0 + 1) r1 r2 r3 r4 r5 (by omega) (by omega) h1a (by omega) h2a h2b h3a h3b h4a h4b h5a h5b
  have h01 := pg34Gate_in_band r0 (r1 + 1) r2 r3 r4 r5 h0a (by omega) (by omega) (by omega) h2a h2b h3a h3b h4a h4b h5a h5b
  have h00 := pg34Gate_in_band r0 r1 r2 r3 r4 r5 h0a (by omega) h1a (by omega) h2a h2b h3a h3b h4a h4b h5a h5b
  rw [h11, h10, h01, h00]
  have hs0 : r0 + 1 - 60 = (r0 - 60) + 1 := by omega
  have hs1 : r1 + 1 - 60 = (r1 - 60) + 1 := by omega
  rw [hs0, hs1,
      int_add_one_mul_add_one (r0 - 60) (r1 - 60),
      int_add_one_mul (r0 - 60) (r1 - 60),
      int_mul_add_one (r0 - 60) (r1 - 60),
      int_add_one_mul (r1 - 60) (r2 - 60),
      int_mul_add_one (r5 - 60) (r0 - 60)]
  omega

theorem pg34CiV2GateBps_hessian_23_eq_2
    (r0 r1 r2 r3 r4 r5 : Int)
    (h0a : 60 ≤ r0) (h0b : r0 ≤ 100)
    (h1a : 60 ≤ r1) (h1b : r1 ≤ 100)
    (h2a : 60 ≤ r2) (h2b : r2 ≤ 99)
    (h3a : 60 ≤ r3) (h3b : r3 ≤ 99)
    (h4a : 60 ≤ r4) (h4b : r4 ≤ 100)
    (h5a : 60 ≤ r5) (h5b : r5 ≤ 100) :
    pg34CiV2GateBps r0 r1 (r2 + 1) (r3 + 1) r4 r5 -
      pg34CiV2GateBps r0 r1 (r2 + 1) r3 r4 r5 -
      pg34CiV2GateBps r0 r1 r2 (r3 + 1) r4 r5 +
      pg34CiV2GateBps r0 r1 r2 r3 r4 r5 = 2 := by
  have h11 := pg34Gate_in_band r0 r1 (r2 + 1) (r3 + 1) r4 r5 h0a h0b h1a h1b (by omega) (by omega) (by omega) (by omega) h4a h4b h5a h5b
  have h10 := pg34Gate_in_band r0 r1 (r2 + 1) r3 r4 r5 h0a h0b h1a h1b (by omega) (by omega) h3a (by omega) h4a h4b h5a h5b
  have h01 := pg34Gate_in_band r0 r1 r2 (r3 + 1) r4 r5 h0a h0b h1a h1b h2a (by omega) (by omega) (by omega) h4a h4b h5a h5b
  have h00 := pg34Gate_in_band r0 r1 r2 r3 r4 r5 h0a h0b h1a h1b h2a (by omega) h3a (by omega) h4a h4b h5a h5b
  rw [h11, h10, h01, h00]
  have hs2 : r2 + 1 - 60 = (r2 - 60) + 1 := by omega
  have hs3 : r3 + 1 - 60 = (r3 - 60) + 1 := by omega
  rw [hs2, hs3,
      int_add_one_mul_add_one (r2 - 60) (r3 - 60),
      int_add_one_mul (r2 - 60) (r3 - 60),
      int_mul_add_one (r2 - 60) (r3 - 60),
      int_mul_add_one (r1 - 60) (r2 - 60),
      int_add_one_mul (r3 - 60) (r4 - 60)]
  omega

theorem pg34CiV2GateBps_hessian_50_eq_2
    (r0 r1 r2 r3 r4 r5 : Int)
    (h0a : 60 ≤ r0) (h0b : r0 ≤ 99)
    (h1a : 60 ≤ r1) (h1b : r1 ≤ 100)
    (h2a : 60 ≤ r2) (h2b : r2 ≤ 100)
    (h3a : 60 ≤ r3) (h3b : r3 ≤ 100)
    (h4a : 60 ≤ r4) (h4b : r4 ≤ 100)
    (h5a : 60 ≤ r5) (h5b : r5 ≤ 99) :
    pg34CiV2GateBps (r0 + 1) r1 r2 r3 r4 (r5 + 1) -
      pg34CiV2GateBps (r0 + 1) r1 r2 r3 r4 r5 -
      pg34CiV2GateBps r0 r1 r2 r3 r4 (r5 + 1) +
      pg34CiV2GateBps r0 r1 r2 r3 r4 r5 = 2 := by
  have h11 := pg34Gate_in_band (r0 + 1) r1 r2 r3 r4 (r5 + 1) (by omega) (by omega) h1a h1b h2a h2b h3a h3b h4a h4b (by omega) (by omega)
  have h10 := pg34Gate_in_band (r0 + 1) r1 r2 r3 r4 r5 (by omega) (by omega) h1a h1b h2a h2b h3a h3b h4a h4b h5a (by omega)
  have h01 := pg34Gate_in_band r0 r1 r2 r3 r4 (r5 + 1) h0a (by omega) h1a h1b h2a h2b h3a h3b h4a h4b (by omega) (by omega)
  have h00 := pg34Gate_in_band r0 r1 r2 r3 r4 r5 h0a (by omega) h1a h1b h2a h2b h3a h3b h4a h4b h5a (by omega)
  rw [h11, h10, h01, h00]
  have hs0 : r0 + 1 - 60 = (r0 - 60) + 1 := by omega
  have hs5 : r5 + 1 - 60 = (r5 - 60) + 1 := by omega
  rw [hs0, hs5,
      int_add_one_mul_add_one (r5 - 60) (r0 - 60),
      int_add_one_mul (r5 - 60) (r0 - 60),
      int_mul_add_one (r5 - 60) (r0 - 60),
      int_add_one_mul (r0 - 60) (r1 - 60),
      int_mul_add_one (r4 - 60) (r5 - 60)]
  omega

-- Mandatory #print axioms audit on all 22 public theorems
#print axioms cacheKeyValid_iff_all_components
#print axioms threads_env_invariant
#print axioms linker_preload_invalidates_cache
#print axioms dirty_lake_env_lean_rejected
#print axioms unsafe_trust_nonzero_rejected
#print axioms unsafe_skip_kernel_tc_rejected
#print axioms import_cycle_forces_zero_restorable
#print axioms cache_miss_forces_full_replay
#print axioms restorable_replay_partition_conservation
#print axioms transitive_dep_dirty_excludes_downstream
#print axioms extracted_change_forces_dependent_replay
#print axioms toctou_olean_mutation_rejected
#print axioms statement_pin_accepts_iff
#print axioms vendi_dedup_strictly_shrinks_on_clone
#print axioms pg34CiV2GateBps_ood_low_r0
#print axioms pg34CiV2GateBps_sub60_r0
#print axioms pg34CiV2GateBps_anchors
#print axioms pg34CiV2GateBps_separation_cliff
#print axioms pg34CiV2GateBps_strict_unit_step_r0
#print axioms pg34CiV2GateBps_hessian_01_eq_2
#print axioms pg34CiV2GateBps_hessian_23_eq_2
#print axioms pg34CiV2GateBps_hessian_50_eq_2

end ProofGatePg34CiV2Soundness
