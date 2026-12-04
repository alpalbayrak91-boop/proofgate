-- SPDX-License-Identifier: MIT
/-!
  ProofGatePreflightV2Soundness.lean (v2.1)

  What this file PROVES (10 universal theorems over all GateInputV2 and
  List AxiomTag, without finite decide checks or incomplete proofs):
  1. `backendSucceeded_iff`: exact characterization of backend acceptance
     (primary sandbox ok, or bulkheadBusy with host fallback ok).
  2. `allAxiomsAllowed_iff`: list-level axiom allowlist check holds iff every
     axiom tag in the parsed axiom report is one of the 3 standard Lean axioms
     (`tagPropext`, `tagClassicalChoice`, `tagQuotSound`).
  3. `proofgate_v2_sound_and_complete`: exact equivalence between
     `evaluateGateV2 inp = .accepted` and `SoundnessInvariantV2 inp`.
  4. `disallowed_axiom_always_rejected`: any disallowed axiom tag anywhere in
     `reportedAxioms` causes `evaluateGateV2` to reject.
  5. `spoofed_stdout_always_rejected`: whenever `axiomReportCount != 1`
     (missing report = 0 or duplicate lines >= 2), `evaluateGateV2` rejects.
  6. `malformed_stdout_always_rejected`: unanchored or mixed axiom-report lines
     (bypass vector 5D) always cause `evaluateGateV2` to reject.
  7. `duplicate_or_shadowed_target_always_rejected`: namespace-shadowed or
     duplicate target theorem declarations (bypass vector 5A) always reject.
  8. `forbidden_or_directive_always_rejected`: any forbidden token (including
     bypass vector 5B kernel-skip options) or forbidden directive rejects.
  9. `signature_mismatch_always_rejected`: any signature mismatch rejects.
  10. `fallback_only_on_bulkhead_busy`: host fallback is accepted only when
      `hubOutcome = .bulkheadBusy` and `hostOutcome = some .ok`.

  What this file DOES NOT prove:
  - It formalizes the boolean/list decision layer over tokenized inputs and
    parsed axiom reports; it does not formalize the Python character lexer
    (such as char-literal handling for vector 5C) or Lean 4's C++ kernel.
-/

namespace ProofGatePreflightV2Soundness

inductive AxiomTag where
  | tagPropext
  | tagClassicalChoice
  | tagQuotSound
  | tagIncompleteProof
  | tagBoolReduction
  | tagNatReduction
  | tagCompilerTrust
  | tagCustom
  deriving DecidableEq, Repr

def isAllowedAxiom : AxiomTag → Bool
  | .tagPropext => true
  | .tagClassicalChoice => true
  | .tagQuotSound => true
  | _ => false

def allAxiomsAllowed : List AxiomTag → Bool
  | [] => true
  | a :: rest => isAllowedAxiom a && allAxiomsAllowed rest

inductive SandboxOutcome where
  | ok
  | bulkheadBusy
  | failed
  deriving DecidableEq, Repr

inductive HostOutcome where
  | ok
  | failed
  deriving DecidableEq, Repr

inductive GateErrorV2 where
  | forbiddenConstruct
  | forbiddenDirective
  | hedefTeoremEksik
  | duplicateOrShadowedTarget
  | ifadeDegisti
  | executionFailed
  | missingAxiomReport
  | stdoutSpoofDetected
  | disallowedAxiom
  deriving DecidableEq, Repr

inductive GateDecisionV2 where
  | accepted
  | rejected (err : GateErrorV2)
  deriving DecidableEq, Repr

structure GateInputV2 where
  hasForbiddenToken : Bool
  hasForbiddenDirective : Bool
  targetTheoremFound : Bool
  hasDuplicateOrShadowedTarget : Bool
  signatureExactMatch : Bool
  hubOutcome : SandboxOutcome
  hostOutcome : Option HostOutcome
  axiomReportCount : Nat
  hasMalformedStdout : Bool
  reportedAxioms : List AxiomTag
  deriving DecidableEq, Repr

def backendSucceeded (inp : GateInputV2) : Bool :=
  match inp.hubOutcome with
  | .ok => true
  | .bulkheadBusy =>
      match inp.hostOutcome with
      | some .ok => true
      | _ => false
  | .failed => false

def evaluateGateV2 (inp : GateInputV2) : GateDecisionV2 :=
  if inp.hasForbiddenToken then
    .rejected .forbiddenConstruct
  else if inp.hasForbiddenDirective then
    .rejected .forbiddenDirective
  else if !inp.targetTheoremFound then
    .rejected .hedefTeoremEksik
  else if inp.hasDuplicateOrShadowedTarget then
    .rejected .duplicateOrShadowedTarget
  else if !inp.signatureExactMatch then
    .rejected .ifadeDegisti
  else if !backendSucceeded inp then
    .rejected .executionFailed
  else if inp.hasMalformedStdout then
    .rejected .stdoutSpoofDetected
  else if inp.axiomReportCount == 0 then
    .rejected .missingAxiomReport
  else if inp.axiomReportCount != 1 then
    .rejected .stdoutSpoofDetected
  else if !allAxiomsAllowed inp.reportedAxioms then
    .rejected .disallowedAxiom
  else
    .accepted

def SoundnessInvariantV2 (inp : GateInputV2) : Prop :=
  inp.hasForbiddenToken = false ∧
  inp.hasForbiddenDirective = false ∧
  inp.targetTheoremFound = true ∧
  inp.hasDuplicateOrShadowedTarget = false ∧
  inp.signatureExactMatch = true ∧
  (inp.hubOutcome = .ok ∨ (inp.hubOutcome = .bulkheadBusy ∧ inp.hostOutcome = some .ok)) ∧
  inp.hasMalformedStdout = false ∧
  inp.axiomReportCount = 1 ∧
  (∀ a ∈ inp.reportedAxioms, isAllowedAxiom a = true)

theorem backendSucceeded_iff (inp : GateInputV2) :
    backendSucceeded inp = true ↔
      (inp.hubOutcome = .ok ∨ (inp.hubOutcome = .bulkheadBusy ∧ inp.hostOutcome = some .ok)) := by
  unfold backendSucceeded
  cases inp.hubOutcome with
  | ok => simp
  | failed => simp
  | bulkheadBusy =>
      cases inp.hostOutcome with
      | none => simp
      | some h => cases h <;> simp

theorem allAxiomsAllowed_iff (axs : List AxiomTag) :
    allAxiomsAllowed axs = true ↔ ∀ a ∈ axs, isAllowedAxiom a = true := by
  induction axs with
  | nil =>
      simp [allAxiomsAllowed]
  | cons head tail ih =>
      simp [allAxiomsAllowed, ih]

theorem proofgate_v2_sound_and_complete (inp : GateInputV2) :
    evaluateGateV2 inp = .accepted ↔ SoundnessInvariantV2 inp := by
  unfold evaluateGateV2 SoundnessInvariantV2
  by_cases hForb : inp.hasForbiddenToken = true
  · simp [hForb]
  · have hForbF : inp.hasForbiddenToken = false := Bool.eq_false_iff.mpr hForb
    by_cases hDir : inp.hasForbiddenDirective = true
    · simp [hForbF, hDir]
    · have hDirF : inp.hasForbiddenDirective = false := Bool.eq_false_iff.mpr hDir
      by_cases hFound : inp.targetTheoremFound = true
      · by_cases hDup : inp.hasDuplicateOrShadowedTarget = true
        · simp [hForbF, hDirF, hFound, hDup]
        · have hDupF : inp.hasDuplicateOrShadowedTarget = false := Bool.eq_false_iff.mpr hDup
          by_cases hSig : inp.signatureExactMatch = true
          · by_cases hBack : backendSucceeded inp = true
            · by_cases hMal : inp.hasMalformedStdout = true
              · simp [hForbF, hDirF, hFound, hDupF, hSig, hBack, hMal]
              · have hMalF : inp.hasMalformedStdout = false := Bool.eq_false_iff.mpr hMal
                by_cases hZero : inp.axiomReportCount = 0
                · simp [hForbF, hDirF, hFound, hDupF, hSig, hBack, hMalF, hZero]
                · by_cases hOne : inp.axiomReportCount = 1
                  · by_cases hAx : allAxiomsAllowed inp.reportedAxioms = true
                    · simp [hForbF, hDirF, hFound, hDupF, hSig, hBack, hMalF, hOne, hAx,
                            (backendSucceeded_iff inp).mp hBack]
                      exact (allAxiomsAllowed_iff inp.reportedAxioms).mp hAx
                    · have hNotAx : ¬ (∀ a ∈ inp.reportedAxioms, isAllowedAxiom a = true) :=
                        fun h => hAx ((allAxiomsAllowed_iff inp.reportedAxioms).mpr h)
                      simp [hForbF, hDirF, hFound, hDupF, hSig, hBack, hMalF, hOne, hAx, hNotAx]
                  · simp [hForbF, hDirF, hFound, hDupF, hSig, hBack, hMalF, hZero, hOne]
            · have hNotBack :
                  ¬ (inp.hubOutcome = .ok ∨ (inp.hubOutcome = .bulkheadBusy ∧ inp.hostOutcome = some .ok)) :=
                fun h => hBack ((backendSucceeded_iff inp).mpr h)
              simp [hForbF, hDirF, hFound, hDupF, hSig, hBack, hNotBack]
          · simp [hForbF, hDirF, hFound, hDupF, hSig]
      · simp [hForbF, hDirF, hFound]

theorem disallowed_axiom_always_rejected (inp : GateInputV2) (a : AxiomTag)
    (hMem : a ∈ inp.reportedAxioms) (hDis : isAllowedAxiom a = false) :
    evaluateGateV2 inp ≠ .accepted := by
  intro hAcc
  have hInv := (proofgate_v2_sound_and_complete inp).mp hAcc
  have hOk := hInv.2.2.2.2.2.2.2.2 a hMem
  rw [hDis] at hOk
  cases hOk

theorem spoofed_stdout_always_rejected (inp : GateInputV2)
    (hNe : inp.axiomReportCount ≠ 1) :
    evaluateGateV2 inp ≠ .accepted := by
  intro hAcc
  have hInv := (proofgate_v2_sound_and_complete inp).mp hAcc
  exact hNe hInv.2.2.2.2.2.2.2.1

theorem malformed_stdout_always_rejected (inp : GateInputV2)
    (hMal : inp.hasMalformedStdout = true) :
    evaluateGateV2 inp ≠ .accepted := by
  intro hAcc
  have hInv := (proofgate_v2_sound_and_complete inp).mp hAcc
  have hFalse := hInv.2.2.2.2.2.2.1
  rw [hMal] at hFalse
  cases hFalse

theorem duplicate_or_shadowed_target_always_rejected (inp : GateInputV2)
    (hDup : inp.hasDuplicateOrShadowedTarget = true) :
    evaluateGateV2 inp ≠ .accepted := by
  intro hAcc
  have hInv := (proofgate_v2_sound_and_complete inp).mp hAcc
  have hFalse := hInv.2.2.2.1
  rw [hDup] at hFalse
  cases hFalse

theorem forbidden_or_directive_always_rejected (inp : GateInputV2)
    (hBad : inp.hasForbiddenToken = true ∨ inp.hasForbiddenDirective = true) :
    evaluateGateV2 inp ≠ .accepted := by
  intro hAcc
  have hInv := (proofgate_v2_sound_and_complete inp).mp hAcc
  cases hBad with
  | inl hT =>
      have h1 := hInv.1
      rw [hT] at h1
      cases h1
  | inr hD =>
      have h2 := hInv.2.1
      rw [hD] at h2
      cases h2

theorem signature_mismatch_always_rejected (inp : GateInputV2)
    (hBad : inp.signatureExactMatch = false) :
    evaluateGateV2 inp ≠ .accepted := by
  intro hAcc
  have hInv := (proofgate_v2_sound_and_complete inp).mp hAcc
  have hSig := hInv.2.2.2.2.1
  rw [hBad] at hSig
  cases hSig

theorem fallback_only_on_bulkhead_busy (inp : GateInputV2)
    (h : evaluateGateV2 inp = .accepted)
    (hNotHub : inp.hubOutcome ≠ .ok) :
    inp.hubOutcome = .bulkheadBusy ∧ inp.hostOutcome = some .ok := by
  have hInv := (proofgate_v2_sound_and_complete inp).mp h
  cases hInv.2.2.2.2.2.1 with
  | inl hOk => exact False.elim (hNotHub hOk)
  | inr hFb => exact hFb

#print axioms backendSucceeded_iff
#print axioms allAxiomsAllowed_iff
#print axioms proofgate_v2_sound_and_complete
#print axioms disallowed_axiom_always_rejected
#print axioms spoofed_stdout_always_rejected
#print axioms malformed_stdout_always_rejected
#print axioms duplicate_or_shadowed_target_always_rejected
#print axioms forbidden_or_directive_always_rejected
#print axioms signature_mismatch_always_rejected
#print axioms fallback_only_on_bulkhead_busy

end ProofGatePreflightV2Soundness
