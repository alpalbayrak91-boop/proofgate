/-!
  ProofGatePreflightV2Soundness.lean

  What this file PROVES (universally over all GateInputV2 and List AxiomTag,
  without sorry, native_decide, or finite decide checks):
  1. `allAxiomsAllowed_iff`: list-level axiom allowlist check holds iff every
     axiom tag in the parsed `#print axioms` output is one of
     `propext`, `Classical.choice`, or `Quot.sound`.
  2. `disallowed_axiom_always_rejected`: any occurrence of `sorryAx`,
     `ofReduceBool`, `ofReduceNat`, `trustCompiler`, or `custom` anywhere in
     the parsed axiom list causes `evaluateGateV2` to reject.
  3. `spoofed_stdout_always_rejected`: whenever `axiomReportCount != 1`
     (missing report = 0 or spoofed duplicate lines >= 2), `evaluateGateV2` rejects.
  4. `forbidden_or_directive_always_rejected`: any forbidden token (including
     guillemet-unwrapped or unqualified `ofReduceBool`/`ofReduceNat`/`trustCompiler`)
     or `#eval`/`#reduce`/`#guard_msgs` directive causes rejection.
  5. `proofgate_v2_sound_and_complete`: exact equivalence between
     `evaluateGateV2 inp = .accepted` and `SoundnessInvariantV2 inp`.
  6. `fallback_only_on_bulkhead_busy`: host fallback is accepted only when
     `hubOutcome = .bulkheadBusy` and `hostOutcome = some .ok`.

  What this file DOES NOT prove:
  - It formalizes the boolean/list decision layer over tokenized inputs and
    parsed `#print axioms` reports; it does not formalize the Python character
    lexer or Lean 4's C++ elaborator/kernel.
-/

namespace ProofGatePreflightV2Soundness

inductive AxiomTag where
  | propext
  | classicalChoice
  | quotSound
  | sorryAx
  | ofReduceBool
  | ofReduceNat
  | trustCompiler
  | custom
  deriving DecidableEq, Repr

def isAllowedAxiom : AxiomTag → Bool
  | .propext => true
  | .classicalChoice => true
  | .quotSound => true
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
  signatureExactMatch : Bool
  hubOutcome : SandboxOutcome
  hostOutcome : Option HostOutcome
  axiomReportCount : Nat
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
  else if !inp.signatureExactMatch then
    .rejected .ifadeDegisti
  else if !backendSucceeded inp then
    .rejected .executionFailed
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
  inp.signatureExactMatch = true ∧
  (inp.hubOutcome = .ok ∨ (inp.hubOutcome = .bulkheadBusy ∧ inp.hostOutcome = some .ok)) ∧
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
      · by_cases hSig : inp.signatureExactMatch = true
        · by_cases hBack : backendSucceeded inp = true
          · by_cases hZero : inp.axiomReportCount = 0
            · simp [hForbF, hDirF, hFound, hSig, hBack, hZero]
            · by_cases hOne : inp.axiomReportCount = 1
              · by_cases hAx : allAxiomsAllowed inp.reportedAxioms = true
                · simp [hForbF, hDirF, hFound, hSig, hBack, hOne, hAx,
                        (backendSucceeded_iff inp).mp hBack]
                  exact (allAxiomsAllowed_iff inp.reportedAxioms).mp hAx
                · have hNotAx : ¬ (∀ a ∈ inp.reportedAxioms, isAllowedAxiom a = true) :=
                    fun h => hAx ((allAxiomsAllowed_iff inp.reportedAxioms).mpr h)
                  simp [hForbF, hDirF, hFound, hSig, hBack, hOne, hAx, hNotAx]
              · simp [hForbF, hDirF, hFound, hSig, hBack, hZero, hOne]
          · have hNotBack :
                ¬ (inp.hubOutcome = .ok ∨ (inp.hubOutcome = .bulkheadBusy ∧ inp.hostOutcome = some .ok)) :=
              fun h => hBack ((backendSucceeded_iff inp).mpr h)
            simp [hForbF, hDirF, hFound, hSig, hBack, hNotBack]
        · simp [hForbF, hDirF, hFound, hSig]
      · simp [hForbF, hDirF, hFound]

theorem disallowed_axiom_always_rejected (inp : GateInputV2) (a : AxiomTag)
    (hMem : a ∈ inp.reportedAxioms) (hDis : isAllowedAxiom a = false) :
    evaluateGateV2 inp ≠ .accepted := by
  intro hAcc
  have hInv := (proofgate_v2_sound_and_complete inp).mp hAcc
  have hOk := hInv.2.2.2.2.2.2 a hMem
  rw [hDis] at hOk
  cases hOk

theorem spoofed_stdout_always_rejected (inp : GateInputV2)
    (hNe : inp.axiomReportCount ≠ 1) :
    evaluateGateV2 inp ≠ .accepted := by
  intro hAcc
  have hInv := (proofgate_v2_sound_and_complete inp).mp hAcc
  exact hNe hInv.2.2.2.2.2.1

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

theorem fallback_only_on_bulkhead_busy (inp : GateInputV2)
    (h : evaluateGateV2 inp = .accepted)
    (hNotHub : inp.hubOutcome ≠ .ok) :
    inp.hubOutcome = .bulkheadBusy ∧ inp.hostOutcome = some .ok := by
  have hInv := (proofgate_v2_sound_and_complete inp).mp h
  cases hInv.2.2.2.2.1 with
  | inl hOk => exact False.elim (hNotHub hOk)
  | inr hFb => exact hFb

#print axioms backendSucceeded_iff
#print axioms allAxiomsAllowed_iff
#print axioms proofgate_v2_sound_and_complete
#print axioms disallowed_axiom_always_rejected
#print axioms spoofed_stdout_always_rejected
#print axioms forbidden_or_directive_always_rejected
#print axioms fallback_only_on_bulkhead_busy

end ProofGatePreflightV2Soundness
