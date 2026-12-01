-- SPDX-License-Identifier: MIT
/- 
  ProofGate PG-34 v3 — Hardened Certified .olean Cache, CLI Invocation,
  Transitive Extracted-Change Replay Closure, Cycle/Digest Fail-Closed,
  Statement-Pin & Claim-Map Soundness (Pure Init, 0 sorry, 0 warnings, 0 custom axioms).
-/

namespace ProofGatePg34V3

structure CmdSpec where
  isExactLakeEnvLean : Bool
  isNormalizedEnvLean : Bool
  upstreamDirty : Bool
  trustLevel : Nat
  waeDisabled : Bool
  skipKernelTC : Bool
  deriving DecidableEq, Repr

def v2InvocationSafe (c : CmdSpec) : Bool :=
  !(c.isExactLakeEnvLean && c.upstreamDirty)

def v3InvocationSafe (c : CmdSpec) : Bool :=
  !(c.isNormalizedEnvLean && c.upstreamDirty)
  && (c.trustLevel == 0)
  && !c.waeDisabled
  && !c.skipKernelTC

theorem thm01_v2_flag_bypass_witness :
    let c : CmdSpec := {
      isExactLakeEnvLean := false,
      isNormalizedEnvLean := true,
      upstreamDirty := true,
      trustLevel := 0,
      waeDisabled := false,
      skipKernelTC := false
    }
    v2InvocationSafe c = true ∧ v3InvocationSafe c = false := by
  decide

theorem thm02_v2_unsafe_trust_bypass_witness :
    let c : CmdSpec := {
      isExactLakeEnvLean := false,
      isNormalizedEnvLean := false,
      upstreamDirty := false,
      trustLevel := 1000,
      waeDisabled := true,
      skipKernelTC := true
    }
    v2InvocationSafe c = true ∧ v3InvocationSafe c = false := by
  decide

theorem thm03_v3_invocation_sound (c : CmdSpec) :
    v3InvocationSafe c = true →
      (c.isNormalizedEnvLean && c.upstreamDirty) = false ∧
      c.trustLevel = 0 ∧
      c.waeDisabled = false ∧
      c.skipKernelTC = false := by
  intro h
  cases hNorm : c.isNormalizedEnvLean <;>
  cases hDirty : c.upstreamDirty <;>
  cases hWae : c.waeDisabled <;>
  cases hSkip : c.skipKernelTC <;>
  simp [v3InvocationSafe, hNorm, hDirty, hWae, hSkip] at h ⊢ <;>
  exact h

inductive Mod3 where
  | A | B | C
  deriving DecidableEq, Repr

def chainImports : Mod3 → List Mod3
  | .A => []
  | .B => [.A]
  | .C => [.B]

def cycleImports : Mod3 → List Mod3
  | .A => [.B]
  | .B => [.A]
  | .C => []

structure CacheState where
  cacheKeyMatch : Bool
  hasCycle : Bool
  digestValid : Mod3 → Bool
  hashMatch : Mod3 → Bool
  toctouMutated : Mod3 → Bool
  extractedDep : Mod3 → Bool
  extractedChanged : Bool

def v2Seed (st : CacheState) (m : Mod3) : Bool :=
  st.cacheKeyMatch && st.hashMatch m && !(st.toctouMutated m)

def pruneStep (imps : Mod3 → List Mod3) (cur : Mod3 → Bool) (m : Mod3) : Bool :=
  cur m && (imps m).all cur

def prune3 (imps : Mod3 → List Mod3) (seed : Mod3 → Bool) : Mod3 → Bool :=
  pruneStep imps (pruneStep imps (pruneStep imps seed))

private theorem pruneStep_false (imps : Mod3 → List Mod3) (f : Mod3 → Bool) (m : Mod3)
    (h : f m = false) : pruneStep imps f m = false := by
  unfold pruneStep
  rw [h]
  rfl

private theorem prune3_false (imps : Mod3 → List Mod3) (f : Mod3 → Bool) (m : Mod3)
    (h : f m = false) : prune3 imps f m = false := by
  unfold prune3
  apply pruneStep_false
  apply pruneStep_false
  exact pruneStep_false imps f m h

def v2Restorable (imps : Mod3 → List Mod3) (st : CacheState) (m : Mod3) : Bool :=
  prune3 imps (v2Seed st) m

def v2MustReplay (imps : Mod3 → List Mod3) (st : CacheState) (m : Mod3) : Bool :=
  !(v2Restorable imps st m) || st.toctouMutated m || (st.extractedChanged && st.extractedDep m)

def v3Seed (st : CacheState) (m : Mod3) : Bool :=
  st.cacheKeyMatch
  && !st.hasCycle
  && st.digestValid m
  && st.hashMatch m
  && !(st.toctouMutated m)
  && !(st.extractedChanged && st.extractedDep m)

def v3Restorable (imps : Mod3 → List Mod3) (st : CacheState) (m : Mod3) : Bool :=
  prune3 imps (v3Seed st) m

def v3MustReplay (imps : Mod3 → List Mod3) (st : CacheState) (m : Mod3) : Bool :=
  !(v3Restorable imps st m)

def extractedChainState : CacheState := {
  cacheKeyMatch := true,
  hasCycle := false,
  digestValid := fun _ => true,
  hashMatch := fun _ => true,
  toctouMutated := fun _ => false,
  extractedDep := fun m => m == .A,
  extractedChanged := true
}

theorem thm04_v2_extracted_overlap_and_missed_cascade :
    v2Restorable chainImports extractedChainState .A = true ∧
    v2MustReplay chainImports extractedChainState .A = true ∧
    v2MustReplay chainImports extractedChainState .B = false ∧
    v2MustReplay chainImports extractedChainState .C = false := by
  decide

theorem thm05_v3_extracted_cascades_full_chain :
    v3Restorable chainImports extractedChainState .A = false ∧
    v3Restorable chainImports extractedChainState .B = false ∧
    v3Restorable chainImports extractedChainState .C = false ∧
    v3MustReplay chainImports extractedChainState .A = true ∧
    v3MustReplay chainImports extractedChainState .B = true ∧
    v3MustReplay chainImports extractedChainState .C = true := by
  decide

theorem thm06_v3_restorable_replay_disjoint (imps : Mod3 → List Mod3) (st : CacheState) (m : Mod3) :
    ¬ (v3Restorable imps st m = true ∧ v3MustReplay imps st m = true) := by
  unfold v3MustReplay
  cases v3Restorable imps st m <;> simp

theorem thm07_v3_restorable_replay_partition (imps : Mod3 → List Mod3) (st : CacheState) (m : Mod3) :
    v3Restorable imps st m = true ∨ v3MustReplay imps st m = true := by
  unfold v3MustReplay
  cases v3Restorable imps st m <;> simp

def cycleState : CacheState := {
  cacheKeyMatch := true,
  hasCycle := true,
  digestValid := fun _ => true,
  hashMatch := fun _ => true,
  toctouMutated := fun _ => false,
  extractedDep := fun _ => false,
  extractedChanged := false
}

theorem thm08_v2_cycle_failopen_witness :
    v2Restorable cycleImports cycleState .A = true ∧
    v2Restorable cycleImports cycleState .B = true := by
  decide

theorem thm09_v3_cycle_failclosed (imps : Mod3 → List Mod3) (st : CacheState) (m : Mod3) :
    st.hasCycle = true →
      v3Restorable imps st m = false ∧ v3MustReplay imps st m = true := by
  intro hc
  have hseed : v3Seed st m = false := by simp [v3Seed, hc]
  have hrest : v3Restorable imps st m = false := prune3_false imps (v3Seed st) m hseed
  exact ⟨hrest, by simp [v3MustReplay, hrest]⟩

theorem thm10_v3_invalid_digest_failclosed (imps : Mod3 → List Mod3) (st : CacheState) (m : Mod3) :
    st.digestValid m = false →
      v3Restorable imps st m = false ∧ v3MustReplay imps st m = true := by
  intro hd
  have hseed : v3Seed st m = false := by simp [v3Seed, hd]
  have hrest : v3Restorable imps st m = false := prune3_false imps (v3Seed st) m hseed
  exact ⟨hrest, by simp [v3MustReplay, hrest]⟩

def v2PinClaimOk (allMatch : Bool) : Bool := allMatch

def v3PinClaimOk (pinCount claimCount : Nat) (strictIntOk hex64Ok allMatch : Bool) : Bool :=
  (pinCount >= 1) && (claimCount >= 1) && strictIntOk && hex64Ok && allMatch

theorem thm11_v2_empty_manifest_failopen :
    v2PinClaimOk true = true ∧ v3PinClaimOk 0 0 true true true = false := by
  decide

theorem thm12_v3_pin_claim_sound (p c : Nat) (si hx am : Bool) :
    v3PinClaimOk p c si hx am = true →
      p ≥ 1 ∧ c ≥ 1 ∧ si = true ∧ hx = true ∧ am = true := by
  intro h
  simp only [v3PinClaimOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

def v3CacheKeyComplete (tcOk manOk lfOk binsOk fwOk : Bool) : Bool :=
  tcOk && manOk && lfOk && binsOk && fwOk

theorem thm13_v3_cache_key_complete (a b c d e : Bool) :
    v3CacheKeyComplete a b c d e = true →
      a = true ∧ b = true ∧ c = true ∧ d = true ∧ e = true := by
  intro h
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp [v3CacheKeyComplete] at h ⊢

def inDomain (x : Int) : Bool := (0 <= x) && (x <= 100)

def pg34V3GateBps (s1 s2 s3 s4 s5 : Int) : Int :=
  if !(inDomain s1 && inDomain s2 && inDomain s3 && inDomain s4 && inDomain s5) then
    -29000
  else if s1 < 60 || s2 < 60 || s3 < 60 || s4 < 60 || s5 < 60 then
    -26000
  else
    4200
    + 2 * (s1 - 60) + 2 * (s2 - 60) + 2 * (s3 - 60) + 2 * (s4 - 60) + 2 * (s5 - 60)
    + 2 * (s1 - 60) * (s2 - 60)

theorem thm14_gate_ood_reject (s1 s2 s3 s4 s5 : Int) :
    s1 < 0 → pg34V3GateBps s1 s2 s3 s4 s5 = -29000 := by
  intro h
  have hnot : inDomain s1 = false := by
    unfold inDomain
    have : ¬ (0 ≤ s1) := by omega
    simp [this]
  simp [pg34V3GateBps, hnot]

theorem thm15_gate_separation_gap (s1 s2 s3 s4 s5 : Int)
    (h1 : 60 ≤ s1 ∧ s1 ≤ 100) (h2 : 60 ≤ s2 ∧ s2 ≤ 100)
    (h3 : 60 ≤ s3 ∧ s3 ≤ 100) (h4 : 60 ≤ s4 ∧ s4 ≤ 100)
    (h5 : 60 ≤ s5 ∧ s5 ≤ 100) :
    pg34V3GateBps s1 s2 s3 s4 s5 ≥ 4200 := by
  have hd : inDomain s1 = true ∧ inDomain s2 = true ∧ inDomain s3 = true ∧
            inDomain s4 = true ∧ inDomain s5 = true := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (unfold inDomain; simp; omega)
  have hge : ¬(s1 < 60) ∧ ¬(s2 < 60) ∧ ¬(s3 < 60) ∧ ¬(s4 < 60) ∧ ¬(s5 < 60) := by
    omega
  simp [pg34V3GateBps, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2,
        hge.1, hge.2.1, hge.2.2.1, hge.2.2.2.1, hge.2.2.2.2]
  have hprod : 0 ≤ 2 * (s1 - 60) * (s2 - 60) := Int.mul_nonneg (by omega) (by omega)
  omega

theorem thm16_gate_exact_mixed_hessian_12 (s1 s2 s3 s4 s5 : Int)
    (h1 : 60 ≤ s1 ∧ s1 < 100) (h2 : 60 ≤ s2 ∧ s2 < 100)
    (h3 : 60 ≤ s3 ∧ s3 ≤ 100) (h4 : 60 ≤ s4 ∧ s4 ≤ 100)
    (h5 : 60 ≤ s5 ∧ s5 ≤ 100) :
    pg34V3GateBps (s1 + 1) (s2 + 1) s3 s4 s5
    - pg34V3GateBps (s1 + 1) s2 s3 s4 s5
    - pg34V3GateBps s1 (s2 + 1) s3 s4 s5
    + pg34V3GateBps s1 s2 s3 s4 s5 = 2 := by
  have d1 : inDomain s1 = true := by unfold inDomain; simp; omega
  have d1p : inDomain (s1 + 1) = true := by unfold inDomain; simp; omega
  have d2 : inDomain s2 = true := by unfold inDomain; simp; omega
  have d2p : inDomain (s2 + 1) = true := by unfold inDomain; simp; omega
  have d3 : inDomain s3 = true := by unfold inDomain; simp; omega
  have d4 : inDomain s4 = true := by unfold inDomain; simp; omega
  have d5 : inDomain s5 = true := by unfold inDomain; simp; omega
  have g1 : ¬(s1 < 60) := by omega
  have g1p : ¬(s1 + 1 < 60) := by omega
  have g2 : ¬(s2 < 60) := by omega
  have g2p : ¬(s2 + 1 < 60) := by omega
  have g3 : ¬(s3 < 60) := by omega
  have g4 : ¬(s4 < 60) := by omega
  have g5 : ¬(s5 < 60) := by omega
  simp [pg34V3GateBps, d1, d1p, d2, d2p, d3, d4, d5, g1, g1p, g2, g2p, g3, g4, g5]
  have hmul :
      2 * (s1 + 1 - 60) * (s2 + 1 - 60)
      - 2 * (s1 + 1 - 60) * (s2 - 60)
      - 2 * (s1 - 60) * (s2 + 1 - 60)
      + 2 * (s1 - 60) * (s2 - 60) = 2 := by
    have e1 : (s1 + 1 - 60) = (s1 - 60) + 1 := by omega
    have e2 : (s2 + 1 - 60) = (s2 - 60) + 1 := by omega
    rw [e1, e2]
    have ha : ∀ x y : Int,
        2 * (x + 1) * (y + 1) - 2 * (x + 1) * y - 2 * x * (y + 1) + 2 * x * y = 2 := by
      intro x y
      simp only [Int.mul_add, Int.add_mul, Int.mul_one]
      omega
    exact ha (s1 - 60) (s2 - 60)
  omega

#print axioms thm01_v2_flag_bypass_witness
#print axioms thm02_v2_unsafe_trust_bypass_witness
#print axioms thm03_v3_invocation_sound
#print axioms thm04_v2_extracted_overlap_and_missed_cascade
#print axioms thm05_v3_extracted_cascades_full_chain
#print axioms thm06_v3_restorable_replay_disjoint
#print axioms thm07_v3_restorable_replay_partition
#print axioms thm08_v2_cycle_failopen_witness
#print axioms thm09_v3_cycle_failclosed
#print axioms thm10_v3_invalid_digest_failclosed
#print axioms thm11_v2_empty_manifest_failopen
#print axioms thm12_v3_pin_claim_sound
#print axioms thm13_v3_cache_key_complete
#print axioms thm14_gate_ood_reject
#print axioms thm15_gate_separation_gap
#print axioms thm16_gate_exact_mixed_hessian_12

end ProofGatePg34V3
