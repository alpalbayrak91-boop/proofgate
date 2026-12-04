-- SPDX-License-Identifier: MIT
/-!
  ProofGatePreflightV2Soundness.lean

  What this file PROVES (universally over all GateInputV2, List AxiomTag, and LexMode,
  without sorry, native_decide, or finite decide checks):
  1.  `backendSucceeded_iff`: exact condition for hub/host execution success.
  2.  `allAxiomsAllowed_iff`: list-level axiom allowlist check holds iff every
      axiom tag in the parsed `#print axioms` output is `propext`, `Classical.choice`,
      or `Quot.sound`.
  3.  `proofgate_v2_sound_and_complete`: exact equivalence between
      `evaluateGateV2 inp = .accepted` and `SoundnessInvariantV2 inp`.
  4.  `unclosed_delimiter_always_rejected`: any unclosed comment, string, or raw string
      (`r#"..."#`) causes `evaluateGateV2` to reject.
  5.  `unclosed_namespace_always_rejected`: any unclosed `namespace`/`section` stack
      (`unclosedNamespaceDepth != 0`) causes `evaluateGateV2` to reject.
  6.  `missing_theorem_always_rejected`: `targetMatchCount = 0` causes rejection.
  7.  `ambiguous_theorem_always_rejected`: duplicate/shadowed target declarations
      (`targetMatchCount > 1`) cause rejection.
  8.  `shadowed_theorem_always_rejected`: target declared only inside an inner namespace
      (`theoremShadowed = true`) causes rejection.
  9.  `disallowed_axiom_always_rejected`: any non-standard axiom tag (representing
      sorry-axiom, compiler-reduction axioms, or custom axioms) anywhere in
      `reportedAxioms` causes rejection.
  10. `spoofed_stdout_always_rejected`: `axiomReportCount != 1` causes rejection.
  11. `forbidden_or_directive_always_rejected`: any forbidden token (including `elab`/`macro`/`unsafe`)
      or `#eval`/`#reduce`/`#guard_msgs` directive causes rejection.
  12. `fallback_only_on_bulkhead_busy`: host fallback is accepted only when
      `hubOutcome = .bulkheadBusy` and `hostOutcome = some .ok`.
  13. `lexRun_char_literals_preserve_code`: any finite sequence of `Char` quote literals
      scanned from `.code` preserves `.code` mode (never leaks into `.inString`).
  14. `lexRun_raw_string_balanced`: opening a raw string with `h` hashes, scanning any
      body containing no matching `rawClose h` (including arbitrary backslashes and
      mismatched hash counts), and closing with `rawClose h` restores `.code` mode.

  What this file DOES NOT prove:
  - It formalizes the boolean/list decision layer and abstract multi-step lexer transition model;
    it does not formally verify the Python bytecode of `proofgate_preflight_pure_ast_v2.py`
    or Lean 4's C++ elaborator/kernel.
-/

namespace ProofGatePreflightV2Soundness

inductive AxiomTag where
  | propext
  | classicalChoice
  | quotSound
  | sorryTag
  | reduceBoolTag
  | reduceNatTag
  | compilerTrustTag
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
  | unclosedDelimiter
  | forbiddenConstruct
  | forbiddenDirective
  | unclosedNamespace
  | hedefTeoremEksik
  | ambiguousTheorem
  | namespaceShadowedTheorem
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
  hasUnclosedDelimiter : Bool
  hasForbiddenToken : Bool
  hasForbiddenDirective : Bool
  unclosedNamespaceDepth : Nat
  targetMatchCount : Nat
  theoremShadowed : Bool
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
  if inp.hasUnclosedDelimiter then
    .rejected .unclosedDelimiter
  else if inp.hasForbiddenToken then
    .rejected .forbiddenConstruct
  else if inp.hasForbiddenDirective then
    .rejected .forbiddenDirective
  else if inp.unclosedNamespaceDepth != 0 then
    .rejected .unclosedNamespace
  else if inp.targetMatchCount == 0 then
    .rejected .hedefTeoremEksik
  else if inp.targetMatchCount != 1 then
    .rejected .ambiguousTheorem
  else if inp.theoremShadowed then
    .rejected .namespaceShadowedTheorem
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
  inp.hasUnclosedDelimiter = false ∧
  inp.hasForbiddenToken = false ∧
  inp.hasForbiddenDirective = false ∧
  inp.unclosedNamespaceDepth = 0 ∧
  inp.targetMatchCount = 1 ∧
  inp.theoremShadowed = false ∧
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
  by_cases hDelim : inp.hasUnclosedDelimiter = true
  · simp [hDelim]
  · have hDelimF : inp.hasUnclosedDelimiter = false := Bool.eq_false_iff.mpr hDelim
    by_cases hForb : inp.hasForbiddenToken = true
    · simp [hDelimF, hForb]
    · have hForbF : inp.hasForbiddenToken = false := Bool.eq_false_iff.mpr hForb
      by_cases hDir : inp.hasForbiddenDirective = true
      · simp [hDelimF, hForbF, hDir]
      · have hDirF : inp.hasForbiddenDirective = false := Bool.eq_false_iff.mpr hDir
        by_cases hNs : inp.unclosedNamespaceDepth = 0
        · by_cases hZero : inp.targetMatchCount = 0
          · simp [hDelimF, hForbF, hDirF, hNs, hZero]
          · by_cases hOne : inp.targetMatchCount = 1
            · by_cases hShad : inp.theoremShadowed = true
              · simp [hDelimF, hForbF, hDirF, hNs, hOne, hShad]
              · have hShadF : inp.theoremShadowed = false := Bool.eq_false_iff.mpr hShad
                by_cases hSig : inp.signatureExactMatch = true
                · by_cases hBack : backendSucceeded inp = true
                  · by_cases hAxZero : inp.axiomReportCount = 0
                    · simp [hDelimF, hForbF, hDirF, hNs, hOne, hShadF, hSig, hBack, hAxZero]
                    · by_cases hAxOne : inp.axiomReportCount = 1
                      · by_cases hAx : allAxiomsAllowed inp.reportedAxioms = true
                        · simp [hDelimF, hForbF, hDirF, hNs, hOne, hShadF, hSig, hBack,
                                hAxOne, hAx, (backendSucceeded_iff inp).mp hBack]
                          exact (allAxiomsAllowed_iff inp.reportedAxioms).mp hAx
                        · have hNotAx : ¬ (∀ a ∈ inp.reportedAxioms, isAllowedAxiom a = true) :=
                            fun h => hAx ((allAxiomsAllowed_iff inp.reportedAxioms).mpr h)
                          simp [hDelimF, hForbF, hDirF, hNs, hOne, hShadF, hSig, hBack,
                                hAxOne, hAx, hNotAx]
                      · simp [hDelimF, hForbF, hDirF, hNs, hOne, hShadF, hSig, hBack,
                              hAxZero, hAxOne]
                  · have hNotBack :
                        ¬ (inp.hubOutcome = .ok ∨ (inp.hubOutcome = .bulkheadBusy ∧ inp.hostOutcome = some .ok)) :=
                      fun h => hBack ((backendSucceeded_iff inp).mpr h)
                    simp [hDelimF, hForbF, hDirF, hNs, hOne, hShadF, hSig, hBack, hNotBack]
                · simp [hDelimF, hForbF, hDirF, hNs, hOne, hShadF, hSig]
            · simp [hDelimF, hForbF, hDirF, hNs, hZero, hOne]
        · simp [hDelimF, hForbF, hDirF, hNs]

theorem unclosed_delimiter_always_rejected (inp : GateInputV2)
    (hDelim : inp.hasUnclosedDelimiter = true) :
    evaluateGateV2 inp ≠ .accepted := by
  intro hAcc
  have hInv := (proofgate_v2_sound_and_complete inp).mp hAcc
  have h1 := hInv.1
  rw [hDelim] at h1
  cases h1

theorem unclosed_namespace_always_rejected (inp : GateInputV2)
    (hNs : inp.unclosedNamespaceDepth ≠ 0) :
    evaluateGateV2 inp ≠ .accepted := by
  intro hAcc
  have hInv := (proofgate_v2_sound_and_complete inp).mp hAcc
  exact hNs hInv.2.2.2.1

theorem missing_theorem_always_rejected (inp : GateInputV2)
    (hZero : inp.targetMatchCount = 0) :
    evaluateGateV2 inp ≠ .accepted := by
  intro hAcc
  have hInv := (proofgate_v2_sound_and_complete inp).mp hAcc
  have h1 := hInv.2.2.2.2.1
  rw [hZero] at h1
  cases h1

theorem ambiguous_theorem_always_rejected (inp : GateInputV2)
    (hGt : inp.targetMatchCount > 1) :
    evaluateGateV2 inp ≠ .accepted := by
  intro hAcc
  have hInv := (proofgate_v2_sound_and_complete inp).mp hAcc
  have h1 := hInv.2.2.2.2.1
  rw [h1] at hGt
  exact Nat.lt_irrefl 1 hGt

theorem shadowed_theorem_always_rejected (inp : GateInputV2)
    (hShad : inp.theoremShadowed = true) :
    evaluateGateV2 inp ≠ .accepted := by
  intro hAcc
  have hInv := (proofgate_v2_sound_and_complete inp).mp hAcc
  have h1 := hInv.2.2.2.2.2.1
  rw [hShad] at h1
  cases h1

theorem disallowed_axiom_always_rejected (inp : GateInputV2) (a : AxiomTag)
    (hMem : a ∈ inp.reportedAxioms) (hDis : isAllowedAxiom a = false) :
    evaluateGateV2 inp ≠ .accepted := by
  intro hAcc
  have hInv := (proofgate_v2_sound_and_complete inp).mp hAcc
  have hOk := hInv.2.2.2.2.2.2.2.2.2 a hMem
  rw [hDis] at hOk
  cases hOk

theorem spoofed_stdout_always_rejected (inp : GateInputV2)
    (hNe : inp.axiomReportCount ≠ 1) :
    evaluateGateV2 inp ≠ .accepted := by
  intro hAcc
  have hInv := (proofgate_v2_sound_and_complete inp).mp hAcc
  exact hNe hInv.2.2.2.2.2.2.2.2.1

theorem forbidden_or_directive_always_rejected (inp : GateInputV2)
    (hBad : inp.hasForbiddenToken = true ∨ inp.hasForbiddenDirective = true) :
    evaluateGateV2 inp ≠ .accepted := by
  intro hAcc
  have hInv := (proofgate_v2_sound_and_complete inp).mp hAcc
  cases hBad with
  | inl hT =>
      have h1 := hInv.2.1
      rw [hT] at h1
      cases h1
  | inr hD =>
      have h2 := hInv.2.2.1
      rw [hD] at h2
      cases h2

theorem fallback_only_on_bulkhead_busy (inp : GateInputV2)
    (h : evaluateGateV2 inp = .accepted)
    (hNotHub : inp.hubOutcome ≠ .ok) :
    inp.hubOutcome = .bulkheadBusy ∧ inp.hostOutcome = some .ok := by
  have hInv := (proofgate_v2_sound_and_complete inp).mp h
  cases hInv.2.2.2.2.2.2.2.1 with
  | inl hOk => exact False.elim (hNotHub hOk)
  | inr hFb => exact hFb

-- Abstract multi-step lexer state model for Vectors 4B (Char quote literal) and 4C (raw string r#"..."#)
inductive LexMode where
  | code
  | inString
  | inRawString (hashes : Nat)
  deriving DecidableEq, Repr

inductive LexEvent where
  | charLiteral (payload : Char)
  | rawOpen (hashes : Nat)
  | rawBackslash
  | rawClose (hashes : Nat)
  | otherCode
  deriving DecidableEq, Repr

def lexStep (m : LexMode) (ev : LexEvent) : LexMode :=
  match m, ev with
  | .code, .charLiteral _ => .code
  | .code, .rawOpen h => .inRawString h
  | .code, _ => .code
  | .inString, _ => .inString
  | .inRawString h, .rawBackslash => .inRawString h
  | .inRawString h, .rawClose h' => if h == h' then .code else .inRawString h
  | .inRawString h, _ => .inRawString h

def lexRun : LexMode → List LexEvent → LexMode
  | m, [] => m
  | m, e :: es => lexRun (lexStep m e) es

theorem lexRun_append (m : LexMode) (xs ys : List LexEvent) :
    lexRun m (xs ++ ys) = lexRun (lexRun m xs) ys := by
  induction xs generalizing m with
  | nil => rfl
  | cons e es ih => exact ih (lexStep m e)

theorem lexRun_char_literals_preserve_code (cs : List Char) :
    lexRun .code (cs.map LexEvent.charLiteral) = .code := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
      simpa [lexRun, lexStep] using ih

theorem lexRun_raw_body_stays_in_raw (h : Nat) (body : List LexEvent)
    (hNoClose : ∀ e ∈ body, e ≠ .rawClose h) :
    lexRun (.inRawString h) body = .inRawString h := by
  induction body with
  | nil => rfl
  | cons e es ih =>
      have hNe : e ≠ .rawClose h := hNoClose e (by simp)
      have hRest : ∀ x ∈ es, x ≠ .rawClose h := fun x hx => hNoClose x (by simp [hx])
      have hStep : lexStep (.inRawString h) e = .inRawString h := by
        cases e with
        | charLiteral _ => rfl
        | rawOpen _ => rfl
        | rawBackslash => rfl
        | otherCode => rfl
        | rawClose h' =>
            have hNeNat : h ≠ h' := fun heq => hNe (by subst heq; rfl)
            have hBeq : (h == h') = false := beq_false_of_ne hNeNat
            simp [lexStep, hBeq]
      simpa [lexRun, hStep] using ih hRest

theorem lexRun_raw_string_balanced (h : Nat) (body : List LexEvent)
    (hNoClose : ∀ e ∈ body, e ≠ .rawClose h) :
    lexRun .code ([.rawOpen h] ++ body ++ [.rawClose h]) = .code := by
  rw [lexRun_append, lexRun_append]
  have hOpen : lexRun .code [.rawOpen h] = .inRawString h := rfl
  rw [hOpen, lexRun_raw_body_stays_in_raw h body hNoClose]
  simp [lexRun, lexStep]

#print axioms backendSucceeded_iff
#print axioms allAxiomsAllowed_iff
#print axioms proofgate_v2_sound_and_complete
#print axioms unclosed_delimiter_always_rejected
#print axioms unclosed_namespace_always_rejected
#print axioms missing_theorem_always_rejected
#print axioms ambiguous_theorem_always_rejected
#print axioms shadowed_theorem_always_rejected
#print axioms disallowed_axiom_always_rejected
#print axioms spoofed_stdout_always_rejected
#print axioms forbidden_or_directive_always_rejected
#print axioms fallback_only_on_bulkhead_busy
#print axioms lexRun_append
#print axioms lexRun_char_literals_preserve_code
#print axioms lexRun_raw_body_stays_in_raw
#print axioms lexRun_raw_string_balanced

end ProofGatePreflightV2Soundness
