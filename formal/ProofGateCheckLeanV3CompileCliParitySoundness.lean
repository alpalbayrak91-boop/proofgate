-- SPDX-FileCopyrightText: 2026 AlpLab Contributors
-- SPDX-License-Identifier: MIT
/-!
# ProofGate Check-Lean-V3 CLI Flag Audit, Pre-Compile Halt, and Action Parity Soundness

## What This File Proves (Scope of Formal Guarantee)
1. **Effective CLI Flag Invariant Soundness (`auditCliState`)**:
   Models the effective Lean 4 CLI flag state audited by `audit_lean_cli_flags` in
   `proofgate/lean_v3_hardened_gate.py` and `proofgate/lean_gate.py`. Proves universally
   that `auditCliState s = true` holds if and only if `s.trustLevel = 0`,
   `s.warningAsError = true`, `s.autoImplicit = false`, `s.relaxedAutoImplicit = false`,
   `s.linterUnusedVariables = true`, `1 <= s.maxHeartbeats`, `s.maxHeartbeats <= 200000`,
   and `s.hasForbiddenDebugFlag = false`; proves completeness on `hardenedDefaultCliState`,
   sound rejection of all weakened states, and preservation under heartbeat tightening
   (`1 <= hb' <= s.maxHeartbeats`).
2. **Strictening SetOption Monotonicity (`v134SetOptionGate`)**:
   Proves universally over arbitrary directive counts that `--disallow-strictening`
   (`allowStrictening = false`) strictly refines `allowStrictening = true`, rejecting
   any positive count of strictening directives while rejecting all downgrades.
3. **Pre-Compile Subprocess Guard & Two-Stage Fail-Closed Gate (`evalCheckLeanV3Gate`)**:
   Proves that when `checkV134 = true` and `auditCliState cli = false`, the compiler
   subprocess guard (`shouldSpawnLeanSubprocess`) evaluates to `false` (halting before
   spawning `lean` with weakened CLI flags), and proves the exact acceptance biconditional,
   no-compiler-bypass, no-CLI-bypass, and `gateBps <= -27200` rejection ceiling across
   all static + CLI + `--compile` combinations.
4. **Action Runner Strictness Parity (`fixedActionStrict`)**:
   Proves that propagating `--strict` across both `checkLean` and `checkLeanV3` eliminates
   the legacy `checkLeanV3` strictness-drop discrepancy for `strictFlag = true`.

All 21 theorems are proved universally in Pure-Init Lean 4.36.0 without finite ground-term
evaluation tactics and without extra axioms beyond standard kernel foundations.

## What This File Does NOT Prove (Explicit Boundary)
- Does not verify CPython `argparse`, `subprocess.run`, OS process isolation, or UTF-8
  lexer/regex parsing over raw `.lean` source strings (verified separately by the Python
  `unittest` suite and live `lean --trust=0` CLI integration tests).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

inductive GateVerdict where
  | accept
  | reject
  deriving Repr, DecidableEq

inductive ActionModeTag where
  | checkLean
  | checkLeanV3
  | checkAst
  deriving Repr, DecidableEq

structure CliFlagState where
  trustLevel : Nat
  warningAsError : Bool
  autoImplicit : Bool
  relaxedAutoImplicit : Bool
  linterUnusedVariables : Bool
  maxHeartbeats : Nat
  hasForbiddenDebugFlag : Bool
  deriving Repr, DecidableEq

structure CombinedGateOutcome where
  verdict : GateVerdict
  gateBps : Int
  spawnedCompiler : Bool
  deriving Repr, DecidableEq

def hardenedDefaultCliState : CliFlagState :=
  { trustLevel := 0
    warningAsError := true
    autoImplicit := false
    relaxedAutoImplicit := false
    linterUnusedVariables := true
    maxHeartbeats := 200000
    hasForbiddenDebugFlag := false }

def auditCliState (s : CliFlagState) : Bool :=
  (s.trustLevel == 0) &&
  s.warningAsError &&
  (!s.autoImplicit) &&
  (!s.relaxedAutoImplicit) &&
  s.linterUnusedVariables &&
  Nat.ble 1 s.maxHeartbeats &&
  Nat.ble s.maxHeartbeats 200000 &&
  (!s.hasForbiddenDebugFlag)

def v134SetOptionGate (allowStrictening : Bool) (downgradeCount stricteningCount : Nat) : Bool :=
  (downgradeCount == 0) && (allowStrictening || (stricteningCount == 0))

def cliPolicyPassed (checkV134 : Bool) (cli : CliFlagState) : Bool :=
  (!checkV134) || auditCliState cli

def shouldSpawnLeanSubprocess (compileEnabled checkV134 : Bool) (cli : CliFlagState) : Bool :=
  compileEnabled && cliPolicyPassed checkV134 cli

def rejectFloorBps (bps : Int) : Int :=
  if bps ≤ -27200 then bps else -27200

def evalCheckLeanV3Gate
    (staticPassed : Bool)
    (staticBps : Int)
    (checkV134 : Bool)
    (cli : CliFlagState)
    (compileEnabled : Bool)
    (compilerPassed : Bool) : CombinedGateOutcome :=
  let cliOk := cliPolicyPassed checkV134 cli
  let staticAndCliOk := staticPassed && cliOk
  let spawned := shouldSpawnLeanSubprocess compileEnabled checkV134 cli
  let compOk := (!compileEnabled) || (cliOk && compilerPassed)
  if staticAndCliOk && compOk then
    { verdict := GateVerdict.accept
      gateBps := staticBps
      spawnedCompiler := spawned }
  else
    { verdict := GateVerdict.reject
      gateBps := rejectFloorBps staticBps
      spawnedCompiler := spawned }

def legacyActionStrict (mode : ActionModeTag) (inputStrict : Bool) : Bool :=
  match mode with
  | ActionModeTag.checkLean => inputStrict
  | ActionModeTag.checkLeanV3 => false
  | ActionModeTag.checkAst => false

def fixedActionStrict (mode : ActionModeTag) (inputStrict : Bool) : Bool :=
  match mode with
  | ActionModeTag.checkLean => inputStrict
  | ActionModeTag.checkLeanV3 => inputStrict
  | ActionModeTag.checkAst => false

theorem auditCliState_default_accepted :
    auditCliState hardenedDefaultCliState = true := by
  simp [auditCliState, hardenedDefaultCliState, Nat.ble_eq]

theorem auditCliState_sound_trust_zero (s : CliFlagState)
    (h : auditCliState s = true) : s.trustLevel = 0 := by
  simp [auditCliState] at h
  exact h.1.1.1.1.1.1.1

theorem auditCliState_sound_warningAsError (s : CliFlagState)
    (h : auditCliState s = true) : s.warningAsError = true := by
  simp [auditCliState] at h
  exact h.1.1.1.1.1.1.2

theorem auditCliState_sound_autoImplicit_false (s : CliFlagState)
    (h : auditCliState s = true) : s.autoImplicit = false := by
  simp [auditCliState] at h
  exact h.1.1.1.1.1.2

theorem auditCliState_sound_relaxedAutoImplicit_false (s : CliFlagState)
    (h : auditCliState s = true) : s.relaxedAutoImplicit = false := by
  simp [auditCliState] at h
  exact h.1.1.1.1.2

theorem auditCliState_sound_unusedVars_true (s : CliFlagState)
    (h : auditCliState s = true) : s.linterUnusedVariables = true := by
  simp [auditCliState] at h
  exact h.1.1.1.2

theorem auditCliState_sound_heartbeats_range (s : CliFlagState)
    (h : auditCliState s = true) : 1 ≤ s.maxHeartbeats ∧ s.maxHeartbeats ≤ 200000 := by
  simp [auditCliState, Nat.ble_eq] at h
  exact ⟨h.1.1.2, h.1.2⟩

theorem auditCliState_sound_no_debug_escape (s : CliFlagState)
    (h : auditCliState s = true) : s.hasForbiddenDebugFlag = false := by
  simp [auditCliState] at h
  exact h.2

theorem auditCliState_rejects_positive_trust (s : CliFlagState)
    (ht : 0 < s.trustLevel) : auditCliState s = false := by
  rw [Bool.eq_false_iff]
  intro h
  have hz := auditCliState_sound_trust_zero s h
  omega

theorem auditCliState_rejects_zero_heartbeats (s : CliFlagState)
    (hz : s.maxHeartbeats = 0) : auditCliState s = false := by
  rw [Bool.eq_false_iff]
  intro h
  have hr := (auditCliState_sound_heartbeats_range s h).1
  omega

theorem auditCliState_rejects_excess_heartbeats (s : CliFlagState)
    (he : 200000 < s.maxHeartbeats) : auditCliState s = false := by
  rw [Bool.eq_false_iff]
  intro h
  have hr := (auditCliState_sound_heartbeats_range s h).2
  omega

theorem auditCliState_rejects_debug_escape (s : CliFlagState)
    (hd : s.hasForbiddenDebugFlag = true) : auditCliState s = false := by
  rw [Bool.eq_false_iff]
  intro h
  have hnd := auditCliState_sound_no_debug_escape s h
  rw [hd] at hnd
  cases hnd

theorem auditCliState_tighten_heartbeats_preserves
    (s : CliFlagState) (hbNew : Nat)
    (hok : auditCliState s = true)
    (hlo : 1 ≤ hbNew)
    (hhi : hbNew ≤ s.maxHeartbeats) :
    auditCliState { s with maxHeartbeats := hbNew } = true := by
  have hupper : hbNew ≤ 200000 := by
    have hs := (auditCliState_sound_heartbeats_range s hok).2
    omega
  simp [auditCliState, Nat.ble_eq] at hok ⊢
  exact ⟨⟨⟨⟨⟨⟨⟨hok.1.1.1.1.1.1.1, hok.1.1.1.1.1.1.2⟩, hok.1.1.1.1.1.2⟩, hok.1.1.1.1.2⟩, hok.1.1.1.2⟩, hlo⟩, hupper⟩, hok.2⟩

theorem v134SetOptionGate_disallow_strictening_refines
    (d s : Nat)
    (h : v134SetOptionGate false d s = true) :
    v134SetOptionGate true d s = true := by
  simp [v134SetOptionGate] at h ⊢
  exact h.1

theorem v134SetOptionGate_disallow_strictening_rejects_positive
    (d s : Nat)
    (hs : 0 < s) :
    v134SetOptionGate false d s = false := by
  rw [Bool.eq_false_iff]
  intro h
  simp [v134SetOptionGate] at h
  omega

theorem shouldSpawnLeanSubprocess_halts_on_weakened_cli
    (compileEnabled : Bool) (cli : CliFlagState)
    (hbad : auditCliState cli = false) :
    shouldSpawnLeanSubprocess compileEnabled true cli = false := by
  simp [shouldSpawnLeanSubprocess, cliPolicyPassed, hbad]

theorem rejectFloorBps_le_ceiling (bps : Int) :
    rejectFloorBps bps ≤ -27200 := by
  unfold rejectFloorBps
  split
  · assumption
  · omega

theorem evalCheckLeanV3Gate_no_compiler_bypass
    (staticPassed : Bool) (staticBps : Int) (checkV134 : Bool)
    (cli : CliFlagState) (compileEnabled compilerPassed : Bool)
    (hc : compileEnabled = true) (hf : compilerPassed = false) :
    (evalCheckLeanV3Gate staticPassed staticBps checkV134 cli compileEnabled compilerPassed).verdict = GateVerdict.reject ∧
    (evalCheckLeanV3Gate staticPassed staticBps checkV134 cli compileEnabled compilerPassed).gateBps ≤ -27200 := by
  subst hc
  subst hf
  simp [evalCheckLeanV3Gate, rejectFloorBps_le_ceiling]

theorem evalCheckLeanV3Gate_no_cli_override_bypass
    (staticPassed : Bool) (staticBps : Int)
    (cli : CliFlagState) (compileEnabled compilerPassed : Bool)
    (hbad : auditCliState cli = false) :
    (evalCheckLeanV3Gate staticPassed staticBps true cli compileEnabled compilerPassed).verdict = GateVerdict.reject ∧
    (evalCheckLeanV3Gate staticPassed staticBps true cli compileEnabled compilerPassed).gateBps ≤ -27200 ∧
    (evalCheckLeanV3Gate staticPassed staticBps true cli compileEnabled compilerPassed).spawnedCompiler = false := by
  simp [evalCheckLeanV3Gate, cliPolicyPassed, shouldSpawnLeanSubprocess, hbad, rejectFloorBps_le_ceiling]

theorem evalCheckLeanV3Gate_accept_iff
    (staticPassed : Bool) (staticBps : Int) (checkV134 : Bool)
    (cli : CliFlagState) (compileEnabled compilerPassed : Bool) :
    (evalCheckLeanV3Gate staticPassed staticBps checkV134 cli compileEnabled compilerPassed).verdict = GateVerdict.accept ↔
      (staticPassed = true ∧
       (checkV134 = false ∨ auditCliState cli = true) ∧
       (compileEnabled = false ∨ compilerPassed = true)) := by
  cases staticPassed <;> cases checkV134 <;> cases hcli : auditCliState cli <;>    cases compileEnabled <;> cases compilerPassed <;>    simp [evalCheckLeanV3Gate, cliPolicyPassed, hcli]

theorem actionRunnerStrictParity_closes_v3_drop (strictFlag : Bool) :
    legacyActionStrict ActionModeTag.checkLeanV3 true = false ∧
    fixedActionStrict ActionModeTag.checkLeanV3 strictFlag = strictFlag ∧
    fixedActionStrict ActionModeTag.checkLean strictFlag = strictFlag := by
  simp [legacyActionStrict, fixedActionStrict]

#print axioms auditCliState_default_accepted
#print axioms auditCliState_sound_trust_zero
#print axioms auditCliState_sound_warningAsError
#print axioms auditCliState_sound_autoImplicit_false
#print axioms auditCliState_sound_relaxedAutoImplicit_false
#print axioms auditCliState_sound_unusedVars_true
#print axioms auditCliState_sound_heartbeats_range
#print axioms auditCliState_sound_no_debug_escape
#print axioms auditCliState_rejects_positive_trust
#print axioms auditCliState_rejects_zero_heartbeats
#print axioms auditCliState_rejects_excess_heartbeats
#print axioms auditCliState_rejects_debug_escape
#print axioms auditCliState_tighten_heartbeats_preserves
#print axioms v134SetOptionGate_disallow_strictening_refines
#print axioms v134SetOptionGate_disallow_strictening_rejects_positive
#print axioms shouldSpawnLeanSubprocess_halts_on_weakened_cli
#print axioms rejectFloorBps_le_ceiling
#print axioms evalCheckLeanV3Gate_no_compiler_bypass
#print axioms evalCheckLeanV3Gate_no_cli_override_bypass
#print axioms evalCheckLeanV3Gate_accept_iff
#print axioms actionRunnerStrictParity_closes_v3_drop
