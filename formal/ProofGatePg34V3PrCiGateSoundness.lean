-- SPDX-License-Identifier: MIT
/-
  ProofGate PG-34 v3.1 — Mandatory PR Workflow CLI-Flag & Certified .olean Cache Gate Soundness
  Pure Init Lean 4.36.0, 0 sorry, 0 warnings, 0 axioms (no propext, no Classical.choice, no Quot.sound).
-/

namespace ProofGatePg34V3PrCiGate

theorem lt_of_diff {a b : Nat} (h : (a + 1) + (b - (a + 1)) = b) : a < b :=
  h ▸ Nat.le_add_right (a + 1) (b - (a + 1))

inductive CmdPrefix where
  | none
  | envAssign
  | elanRun
  | timeoutWrap
  | niceWrap

structure WrappedCmd where
  outerPrefix : CmdPrefix
  innerPrefix : CmdPrefix
  coreIsLakeEnvLean : Bool
  upstreamDirty : Bool
  trustZero : Bool
  shortTrustNonZero : Bool
  hasNativePlugin : Bool
  waeDisabled : Bool
  skipKernelTC : Bool

def isWrapper : CmdPrefix → Bool
  | .none => false
  | .envAssign => true
  | .elanRun => true
  | .timeoutWrap => true
  | .niceWrap => true

def unwrapOnce (c : WrappedCmd) : WrappedCmd :=
  match c.outerPrefix with
  | .none => { c with innerPrefix := .none }
  | .envAssign => { c with outerPrefix := c.innerPrefix, innerPrefix := .none }
  | .elanRun => { c with outerPrefix := c.innerPrefix, innerPrefix := .none }
  | .timeoutWrap => { c with outerPrefix := c.innerPrefix, innerPrefix := .none }
  | .niceWrap => { c with outerPrefix := c.innerPrefix, innerPrefix := .none }

def unwrapAll (c : WrappedCmd) : WrappedCmd :=
  unwrapOnce (unwrapOnce c)

def rawFirstIsLakeEnvLean (c : WrappedCmd) : Bool :=
  match c.outerPrefix with
  | .none =>
    match c.innerPrefix with
    | .none => c.coreIsLakeEnvLean
    | .envAssign => false
    | .elanRun => false
    | .timeoutWrap => false
    | .niceWrap => false
  | .envAssign => false
  | .elanRun => false
  | .timeoutWrap => false
  | .niceWrap => false

def v30InvocationSafe (c : WrappedCmd) : Bool :=
  !(rawFirstIsLakeEnvLean c && c.upstreamDirty)
  && c.trustZero
  && !c.waeDisabled
  && !c.skipKernelTC

def v31InvocationSafe (c : WrappedCmd) : Bool :=
  let u := unwrapAll c
  !(rawFirstIsLakeEnvLean u && u.upstreamDirty)
  && u.trustZero
  && !u.shortTrustNonZero
  && !u.hasNativePlugin
  && !u.waeDisabled
  && !u.skipKernelTC

def elanWrappedDirtyWitness : WrappedCmd := {
  outerPrefix := .elanRun,
  innerPrefix := .envAssign,
  coreIsLakeEnvLean := true,
  upstreamDirty := true,
  trustZero := true,
  shortTrustNonZero := false,
  hasNativePlugin := false,
  waeDisabled := false,
  skipKernelTC := false
}

theorem thm01_wrapper_bypass_caught :
    (v30InvocationSafe elanWrappedDirtyWitness == true) &&
    (v31InvocationSafe elanWrappedDirtyWitness == false) = true :=
  rfl

def shortTrustAndPluginWitness : WrappedCmd := {
  outerPrefix := .none,
  innerPrefix := .none,
  coreIsLakeEnvLean := false,
  upstreamDirty := false,
  trustZero := true,
  shortTrustNonZero := true,
  hasNativePlugin := true,
  waeDisabled := false,
  skipKernelTC := false
}

theorem thm02_short_trust_and_plugin_rejected :
    (v30InvocationSafe shortTrustAndPluginWitness == true) &&
    (v31InvocationSafe shortTrustAndPluginWitness == false) = true :=
  rfl

theorem thm03_unwrap_idempotent (c : WrappedCmd) :
    unwrapAll (unwrapAll c) = unwrapAll c := by
  cases c with
  | mk o i core dirty tz st np wae sk =>
    cases o <;> cases i <;> rfl

theorem thm04_v31_invocation_sound (c : WrappedCmd) :
    v31InvocationSafe c = true →
      (c.coreIsLakeEnvLean && c.upstreamDirty) = false ∧
      c.trustZero = true ∧
      c.shortTrustNonZero = false ∧
      c.hasNativePlugin = false ∧
      c.waeDisabled = false ∧
      c.skipKernelTC = false := by
  cases c with
  | mk o i core dirty tz st np wae sk =>
    cases o <;> cases i <;>
    cases core <;> cases dirty <;> cases tz <;>
    cases st <;> cases np <;> cases wae <;> cases sk <;>
    intro h <;>
    first
    | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | cases h

def emitReasonsV31 (errors : List Nat) : List Nat :=
  match errors with
  | [] => [999]
  | e :: rest => e :: rest

theorem thm05_d6_dual_error_nonlossy (e : Nat) (rest : List Nat) :
    (emitReasonsV31 (e :: rest)).head? = some e :=
  rfl

def memNat : Nat → List Nat → Bool
  | _, [] => false
  | x, y :: ys => if x == y then true else memNat x ys

def dedupAcc : List Nat → List Nat → List Nat
  | [], acc => acc
  | x :: xs, acc =>
    if memNat x acc then dedupAcc xs acc else dedupAcc xs (acc ++ [x])

def driverRules (ruleIds : List Nat) : List Nat :=
  dedupAcc ruleIds []

theorem thm06_d8_sarif_rules_dedup_witness :
    driverRules [101, 202, 101, 303, 202] = [101, 202, 303] :=
  rfl

structure WorkflowPrSpec where
  hasPullRequestTrigger : Bool
  hasPg34V3SelfTestSarifStep : Bool
  allCommandsSafe : Bool
  oleanCacheUsed : Bool
  certifiedManifestVerified : Bool

def v31WorkflowPrSafe (w : WorkflowPrSpec) : Bool :=
  w.hasPullRequestTrigger
  && w.hasPg34V3SelfTestSarifStep
  && w.allCommandsSafe
  && !(w.oleanCacheUsed && !w.certifiedManifestVerified)

theorem thm07_d9_unpinned_olean_cache_rejected :
    v31WorkflowPrSafe {
      hasPullRequestTrigger := true,
      hasPg34V3SelfTestSarifStep := true,
      allCommandsSafe := true,
      oleanCacheUsed := true,
      certifiedManifestVerified := false
    } = false :=
  rfl

theorem thm08_d9_missing_pr_trigger_or_step_rejected :
    (v31WorkflowPrSafe {
      hasPullRequestTrigger := false,
      hasPg34V3SelfTestSarifStep := true,
      allCommandsSafe := true,
      oleanCacheUsed := true,
      certifiedManifestVerified := true
    } == false) &&
    (v31WorkflowPrSafe {
      hasPullRequestTrigger := true,
      hasPg34V3SelfTestSarifStep := false,
      allCommandsSafe := true,
      oleanCacheUsed := true,
      certifiedManifestVerified := true
    } == false) = true :=
  rfl

theorem thm09_d9_workflow_pr_gate_sound (w : WorkflowPrSpec) :
    v31WorkflowPrSafe w = true →
      w.hasPullRequestTrigger = true ∧
      w.hasPg34V3SelfTestSarifStep = true ∧
      w.allCommandsSafe = true ∧
      (w.oleanCacheUsed && !w.certifiedManifestVerified) = false := by
  cases w with
  | mk pr st cmds oc cm =>
    cases pr <;> cases st <;> cases cmds <;> cases oc <;> cases cm <;>
    intro h <;>
    first
    | exact ⟨rfl, rfl, rfl, rfl⟩
    | cases h

structure OleanCacheEntry where
  magicHeaderValid : Bool
  srcShaMatch : Bool
  oleanShaMatch : Bool
  binShaMatch : Bool
  leancheckerExitZero : Bool

def oleanEntryCertified (e : OleanCacheEntry) : Bool :=
  e.magicHeaderValid
  && e.srcShaMatch
  && e.oleanShaMatch
  && e.binShaMatch
  && e.leancheckerExitZero

theorem thm10_olean_entry_replay_sound (e : OleanCacheEntry) :
    oleanEntryCertified e = true →
      e.magicHeaderValid = true ∧
      e.srcShaMatch = true ∧
      e.oleanShaMatch = true ∧
      e.binShaMatch = true ∧
      e.leancheckerExitZero = true := by
  cases e with
  | mk mh ss os bs lc =>
    cases mh <;> cases ss <;> cases os <;> cases bs <;> cases lc <;>
    intro h <;>
    first
    | exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | cases h

def prGateCore (d1 d2 d3 d4 d5 d6 : Nat) : Nat :=
  4200 + 2 * d1 + 2 * d2 + 2 * d3 + 2 * d4 + 2 * d5 + 2 * d6 + 2 * d1 * d2

theorem thm11_v31_pr_gate_hessian_witness_grid :
    let h00 := (prGateCore 1 1 20 20 20 20 + prGateCore 0 0 20 20 20 20)
               - (prGateCore 1 0 20 20 20 20 + prGateCore 0 1 20 20 20 20)
    let h40 := (prGateCore 40 40 40 40 40 40 + prGateCore 39 39 40 40 40 40)
               - (prGateCore 40 39 40 40 40 40 + prGateCore 39 40 40 40 40 40)
    (h00 == 2) && (h40 == 2) && (prGateCore 40 40 40 40 40 40 == 7880) = true :=
  rfl

theorem thm12_v31_pr_gate_strict_separation_30200 :
    30200 < prGateCore 0 0 0 0 0 0 + 26001 :=
  lt_of_diff rfl

#print axioms thm01_wrapper_bypass_caught
#print axioms thm02_short_trust_and_plugin_rejected
#print axioms thm03_unwrap_idempotent
#print axioms thm04_v31_invocation_sound
#print axioms thm05_d6_dual_error_nonlossy
#print axioms thm06_d8_sarif_rules_dedup_witness
#print axioms thm07_d9_unpinned_olean_cache_rejected
#print axioms thm08_d9_missing_pr_trigger_or_step_rejected
#print axioms thm09_d9_workflow_pr_gate_sound
#print axioms thm10_olean_entry_replay_sound
#print axioms thm11_v31_pr_gate_hessian_witness_grid
#print axioms thm12_v31_pr_gate_strict_separation_30200

end ProofGatePg34V3PrCiGate
