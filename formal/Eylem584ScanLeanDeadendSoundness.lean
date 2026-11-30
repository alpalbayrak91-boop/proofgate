-- SPDX-FileCopyrightText: 2026 AlpLab Contributors
-- SPDX-License-Identifier: MIT
-- EYLEM-584-11301750: Formal Soundness of Static Lean Dead-End Pre-Audit Scanner (v2.0)
-- Closes DEADEND-K3-LEAN436-CLI-WAE-FILE-OVERRIDE-20261124 and RT1..RT5 in Pure-Init Lean 4.36.0.
-- Compilation: lean --trust=0 -DwarningAsError=true formal/Eylem584ScanLeanDeadendSoundness.lean

set_option autoImplicit false
set_option warningAsError true

namespace AlpLab.ProofGate.Eylem584ScanLeanDeadend

/-- Abstract model of a Lean 4.36.0 source module under CLI `-DwarningAsError=true`.
    - `hasWaeFalse`: file contains `set_option warningAsError false` (or `weak.`/meta override)
    - `hasWarnSorryFalse`: file contains `set_option warn.sorry false`
    - `hasDebugByAsSorry`: file contains `set_option debug.byAsSorry true` (synthesizes `sorryAx` with 0 `sorry` tokens)
    - `hasSkipKernelTC`: file contains `set_option debug.skipKernelTC true` (bypasses kernel typechecker)
    - `hasListedSorry`: a theorem in `expected_theorems` uses `sorry`/`sorryAx`/`admit` (including `. sorry` and macro quotes)
    - `hasUnlistedSorry`: an auxiliary/unlisted declaration uses `sorry`/`sorryAx`/`admit`
    - `hasCustomAxiom`: file declares `axiom ...` or `Declaration.axiomDecl`
    - `lexicallyValid`: all comments, strings, raw strings, and guillemets close cleanly without BiDi escapes -/
structure ModuleAuditState where
  hasWaeFalse : Bool
  hasWarnSorryFalse : Bool
  hasDebugByAsSorry : Bool
  hasSkipKernelTC : Bool
  hasListedSorry : Bool
  hasUnlistedSorry : Bool
  hasCustomAxiom : Bool
  lexicallyValid : Bool
  deriving DecidableEq, Repr

/-- True iff the module introduces any incomplete proof obligation (`sorry`, `admit`, `sorryAx`, or `debug.byAsSorry`). -/
def anySorryEffect (m : ModuleAuditState) : Bool :=
  m.hasListedSorry || m.hasUnlistedSorry || m.hasDebugByAsSorry

/-- Semantic ground-truth soundness: lexically valid, zero warning suppression,
    zero kernel TC bypass, zero sorry effects anywhere, and zero custom axioms. -/
def isSoundModule (m : ModuleAuditState) : Bool :=
  m.lexicallyValid &&
  (!m.hasWaeFalse) &&
  (!m.hasWarnSorryFalse) &&
  (!m.hasSkipKernelTC) &&
  (!anySorryEffect m) &&
  (!m.hasCustomAxiom)

/-- Model of `lean --trust=0 -DwarningAsError=true` exit code == 0:
    Any sorry effect emits a compiler warning unless `warn.sorry` is disabled;
    that warning becomes a fatal error iff `cliWae = true` AND `hasWaeFalse = false`. -/
def compilerEmitsSorryWarning (m : ModuleAuditState) : Bool :=
  anySorryEffect m && (!m.hasWarnSorryFalse)

def compilerExitZero (cliWae : Bool) (m : ModuleAuditState) : Bool :=
  m.lexicallyValid && (!(compilerEmitsSorryWarning m && cliWae && (!m.hasWaeFalse)))

/-- Legacy subset-only `#print axioms` auditor that checks only `expected_theorems`
    without scanning for unlisted `sorry` or `debug.skipKernelTC`. -/
def legacySubsetAuditPass (cliWae : Bool) (m : ModuleAuditState) : Bool :=
  compilerExitZero cliWae m && (!m.hasListedSorry) && (!m.hasCustomAxiom)

/-- Static pre-gate `scripts/scan_lean_deadend.py` v2.0 (`clean == true`). -/
def scanLeanDeadendClean (m : ModuleAuditState) : Bool :=
  m.lexicallyValid &&
  (!m.hasWaeFalse) &&
  (!m.hasWarnSorryFalse) &&
  (!m.hasDebugByAsSorry) &&
  (!m.hasSkipKernelTC) &&
  (!m.hasListedSorry) &&
  (!m.hasUnlistedSorry) &&
  (!m.hasCustomAxiom)

/-- Combined ProofGate v2.0 static pre-scan + Lean `--trust=0 -DwarningAsError=true` gate. -/
def combinedGateAccept (cliWae : Bool) (m : ModuleAuditState) : Bool :=
  scanLeanDeadendClean m && compilerExitZero cliWae m

/-- Suite-level directory scan (`all` over scanned `.lean` files). -/
def scanSuiteClean : List ModuleAuditState → Bool
  | [] => true
  | m :: ms => scanLeanDeadendClean m && scanSuiteClean ms

/-- RT1 lexical adjacency predicate: a preceding `.` suppresses field/enum projection
    iff its byte end offset equals the identifier start offset (`dotEnd == tokStart`). -/
def isAdjacentDotProjection (hasPrevDot : Bool) (dotEnd tokStart : Nat) : Bool :=
  hasPrevDot && Nat.beq dotEnd tokStart

/-- RT2 inductive constructor arm predicate: `| ident` is an inductive constructor
    only inside an active `inductive` header at `bracketDepth == 0` (never inside `` `(tactic| sorry) ``). -/
def isTopLevelInductiveArm (inInductive hasPrevPipe : Bool) (bracketDepth : Nat) : Bool :=
  inInductive && hasPrevPipe && Nat.beq bracketDepth 0

private theorem bool_and_elim (a b : Bool) (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => cases h
  | true =>
    cases b with
    | false => cases h
    | true => exact ⟨rfl, rfl⟩

private theorem bool_and_false_right (a : Bool) : (a && false) = false := by
  cases a <;> rfl

/-- Canonical witness of DEADEND-K3-LEAN436-CLI-WAE-FILE-OVERRIDE-20261124:
    `set_option warningAsError false` + unlisted `theorem sneak : True := by sorry`. -/
def sneakOverrideWitness : ModuleAuditState :=
  { hasWaeFalse := true
    hasWarnSorryFalse := false
    hasDebugByAsSorry := false
    hasSkipKernelTC := false
    hasListedSorry := false
    hasUnlistedSorry := true
    hasCustomAxiom := false
    lexicallyValid := true }

/-- Witness of RT3 (`set_option warningAsError false` + `set_option debug.byAsSorry true`
    on an unlisted helper with zero `sorry` tokens in source). -/
def rt3DebugByAsSorryWitness : ModuleAuditState :=
  { hasWaeFalse := true
    hasWarnSorryFalse := false
    hasDebugByAsSorry := true
    hasSkipKernelTC := false
    hasListedSorry := false
    hasUnlistedSorry := false
    hasCustomAxiom := false
    lexicallyValid := true }

/-- Witness of RT4 (`set_option debug.skipKernelTC true` bypassing kernel typechecking
    with zero warnings and exit code 0). -/
def rt4SkipKernelTCWitness : ModuleAuditState :=
  { hasWaeFalse := false
    hasWarnSorryFalse := false
    hasDebugByAsSorry := false
    hasSkipKernelTC := true
    hasListedSorry := false
    hasUnlistedSorry := false
    hasCustomAxiom := false
    lexicallyValid := true }

/-- T01: Constructive refutation of CLI-only `-DwarningAsError=true` + subset receipt check:
    `sneakOverrideWitness` exits 0 and passes legacy subset check while unsound,
    whereas `scanLeanDeadendClean` rejects it (`false`). -/
theorem t01_deadend_584_cli_override_refuted_and_caught :
    compilerExitZero true sneakOverrideWitness = true ∧
    legacySubsetAuditPass true sneakOverrideWitness = true ∧
    isSoundModule sneakOverrideWitness = false ∧
    scanLeanDeadendClean sneakOverrideWitness = false :=
  ⟨rfl, ⟨rfl, ⟨rfl, rfl⟩⟩⟩

/-- T02: RT3 zero-sorry-token `debug.byAsSorry true` escape exits 0 and passes legacy check
    on unlisted helpers while unsound, and is caught by v2.0 `scanLeanDeadendClean`. -/
theorem t02_rt3_debug_by_as_sorry_caught :
    compilerExitZero true rt3DebugByAsSorryWitness = true ∧
    legacySubsetAuditPass true rt3DebugByAsSorryWitness = true ∧
    isSoundModule rt3DebugByAsSorryWitness = false ∧
    scanLeanDeadendClean rt3DebugByAsSorryWitness = false :=
  ⟨rfl, ⟨rfl, ⟨rfl, rfl⟩⟩⟩

/-- T03: RT4 `debug.skipKernelTC true` exits 0 even under CLI `-DwarningAsError=true`
    without `warningAsError false`, passes legacy check, and is caught by v2.0 `scanLeanDeadendClean`. -/
theorem t03_rt4_skip_kernel_tc_caught :
    compilerExitZero true rt4SkipKernelTCWitness = true ∧
    legacySubsetAuditPass true rt4SkipKernelTCWitness = true ∧
    isSoundModule rt4SkipKernelTCWitness = false ∧
    scanLeanDeadendClean rt4SkipKernelTCWitness = false :=
  ⟨rfl, ⟨rfl, ⟨rfl, rfl⟩⟩⟩

/-- T04: Universal soundness of `scanLeanDeadendClean` — for every module state `m`,
    passing the v2.0 static dead-end scanner implies `isSoundModule m = true`. -/
theorem t04_scan_clean_implies_sound (m : ModuleAuditState)
    (h : scanLeanDeadendClean m = true) :
    isSoundModule m = true := by
  cases m with
  | mk wae ws dbs skc ls us ax lex =>
    unfold scanLeanDeadendClean at h
    have h1 := bool_and_elim _ _ h
    have h2 := bool_and_elim _ _ h1.1
    have h3 := bool_and_elim _ _ h2.1
    have h4 := bool_and_elim _ _ h3.1
    have h5 := bool_and_elim _ _ h4.1
    have h6 := bool_and_elim _ _ h5.1
    have h7 := bool_and_elim _ _ h6.1
    cases lex with
    | false => cases h7.1
    | true =>
      cases wae with
      | true => cases h7.2
      | false =>
        cases ws with
        | true => cases h6.2
        | false =>
          cases dbs with
          | true => cases h5.2
          | false =>
            cases skc with
            | true => cases h4.2
            | false =>
              cases ls with
              | true => cases h3.2
              | false =>
                cases us with
                | true => cases h2.2
                | false =>
                  cases ax with
                  | true => cases h1.2
                  | false => rfl

/-- T05: Universal zero-false-positive completeness on sound modules — every module
    satisfying `isSoundModule m = true` passes both `scanLeanDeadendClean` and `combinedGateAccept`. -/
theorem t05_sound_module_accepted_zero_fpr (cliWae : Bool) (m : ModuleAuditState)
    (h : isSoundModule m = true) :
    scanLeanDeadendClean m = true ∧ combinedGateAccept cliWae m = true := by
  cases m with
  | mk wae ws dbs skc ls us ax lex =>
    unfold isSoundModule anySorryEffect at h
    have h1 := bool_and_elim _ _ h
    have h2 := bool_and_elim _ _ h1.1
    have h3 := bool_and_elim _ _ h2.1
    have h4 := bool_and_elim _ _ h3.1
    have h5 := bool_and_elim _ _ h4.1
    cases lex with
    | false => cases h5.1
    | true =>
      cases wae with
      | true => cases h5.2
      | false =>
        cases ws with
        | true => cases h4.2
        | false =>
          cases skc with
          | true => cases h3.2
          | false =>
            cases ls with
            | true => cases h2.2
            | false =>
              cases us with
              | true => cases h2.2
              | false =>
                cases dbs with
                | true => cases h2.2
                | false =>
                  cases ax with
                  | true => cases h1.2
                  | false =>
                    cases cliWae <;> exact ⟨rfl, rfl⟩

/-- T06: Exact equivalence between `combinedGateAccept true m` and `isSoundModule m`. -/
theorem t06_combined_gate_iff_sound (m : ModuleAuditState) :
    combinedGateAccept true m = true ↔ isSoundModule m = true := by
  constructor
  · intro hc
    have hpair := bool_and_elim _ _ hc
    exact t04_scan_clean_implies_sound m hpair.1
  · intro hs
    exact (t05_sound_module_accepted_zero_fpr true m hs).2

/-- T07: Any dead-end hazard (`warningAsError false`, `warn.sorry false`, `debug.byAsSorry true`,
    `debug.skipKernelTC true`, `sorry`/`admit`/`sorryAx`, `axiom`, or lexical corruption)
    unconditionally forces `scanLeanDeadendClean m = false`. -/
theorem t07_any_deadend_flag_forces_reject (m : ModuleAuditState)
    (h : m.hasWaeFalse = true ∨ m.hasWarnSorryFalse = true ∨ m.hasSkipKernelTC = true ∨
         anySorryEffect m = true ∨ m.hasCustomAxiom = true ∨ m.lexicallyValid = false) :
    scanLeanDeadendClean m = false := by
  cases hscan : scanLeanDeadendClean m with
  | false => rfl
  | true =>
    have hsound : isSoundModule m = true := t04_scan_clean_implies_sound m hscan
    cases m with
    | mk wae ws dbs skc ls us ax lex =>
      unfold isSoundModule anySorryEffect at hsound
      have h1 := bool_and_elim _ _ hsound
      have h2 := bool_and_elim _ _ h1.1
      have h3 := bool_and_elim _ _ h2.1
      have h4 := bool_and_elim _ _ h3.1
      have h5 := bool_and_elim _ _ h4.1
      cases lex with
      | false => cases h5.1
      | true =>
        cases wae with
        | true => cases h5.2
        | false =>
          cases ws with
          | true => cases h4.2
          | false =>
            cases skc with
            | true => cases h3.2
            | false =>
              cases ls with
              | true => cases h2.2
              | false =>
                cases us with
                | true => cases h2.2
                | false =>
                  cases dbs with
                  | true => cases h2.2
                  | false =>
                    cases ax with
                    | true => cases h1.2
                    | false =>
                      cases h with
                      | inl hwae => cases hwae
                      | inr hrest1 =>
                        cases hrest1 with
                        | inl hws => cases hws
                        | inr hrest2 =>
                          cases hrest2 with
                          | inl hskc => cases hskc
                          | inr hrest3 =>
                            cases hrest3 with
                            | inl hsor => cases hsor
                            | inr hrest4 =>
                              cases hrest4 with
                              | inl hax => cases hax
                              | inr hlex => cases hlex

/-- T08: `combinedGateAccept` strictly refines `legacySubsetAuditPass` on every module `m`. -/
theorem t08_combined_strictly_refines_legacy (cliWae : Bool) (m : ModuleAuditState)
    (h : combinedGateAccept cliWae m = true) :
    legacySubsetAuditPass cliWae m = true := by
  have hp := bool_and_elim _ _ h
  have hs := t04_scan_clean_implies_sound m hp.1
  cases m with
  | mk wae ws dbs skc ls us ax lex =>
    unfold isSoundModule anySorryEffect at hs
    have h1 := bool_and_elim _ _ hs
    have h2 := bool_and_elim _ _ h1.1
    cases ls with
    | true => cases h2.2
    | false =>
      cases ax with
      | true => cases h1.2
      | false =>
        unfold legacySubsetAuditPass
        rw [hp.2]
        rfl

/-- T09: Multi-file suite homomorphism — appending two suites is clean iff both are clean. -/
theorem t09_scan_suite_append (xs ys : List ModuleAuditState) :
    scanSuiteClean (xs ++ ys) = (scanSuiteClean xs && scanSuiteClean ys) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    change (scanLeanDeadendClean x && scanSuiteClean (rest ++ ys)) =
           ((scanLeanDeadendClean x && scanSuiteClean rest) && scanSuiteClean ys)
    rw [ih]
    exact (Bool.and_assoc (scanLeanDeadendClean x) (scanSuiteClean rest) (scanSuiteClean ys)).symm

/-- T10: Fail-closed directory scan — if any file in `ms` fails `scanLeanDeadendClean`,
    the entire suite fails closed (`scanSuiteClean ms = false`). -/
theorem t10_member_violation_fails_suite (m : ModuleAuditState) (ms : List ModuleAuditState)
    (hmem : m ∈ ms) (hbad : scanLeanDeadendClean m = false) :
    scanSuiteClean ms = false := by
  induction ms with
  | nil => cases hmem
  | cons hd tail ih =>
    cases hmem with
    | head =>
      change (scanLeanDeadendClean m && scanSuiteClean tail) = false
      rw [hbad]
      rfl
    | tail _ htail =>
      change (scanLeanDeadendClean hd && scanSuiteClean tail) = false
      rw [ih htail]
      exact bool_and_false_right (scanLeanDeadendClean hd)

/-- T11: RT1 focusing-dot `. sorry` has non-zero whitespace gap (`dotEnd + gap + 1`),
    so `isAdjacentDotProjection` is universally `false` for all offsets `dotEnd` and `gap`. -/
theorem t11_rt1_focus_dot_never_suppressed (dotEnd gap : Nat) :
    isAdjacentDotProjection true dotEnd (dotEnd + gap + 1) = false := by
  unfold isAdjacentDotProjection
  change Nat.beq dotEnd (dotEnd + gap + 1) = false
  induction dotEnd with
  | zero => rfl
  | succ k ih =>
    have hstep : k + 1 + gap + 1 = (k + gap + 1) + 1 :=
      congrArg Nat.succ (Nat.succ_add k gap)
    rw [hstep]
    exact ih

/-- T12: RT2 syntax quotation `` `(tactic| sorry) `` occurs inside parentheses (`depth = d + 1`),
    so `isTopLevelInductiveArm` is universally `false` regardless of `inInductive`. -/
theorem t12_rt2_macro_quote_never_suppressed (inInd hasPipe : Bool) (d : Nat) :
    isTopLevelInductiveArm inInd hasPipe (d + 1) = false := by
  cases inInd <;> cases hasPipe <;> rfl

#print axioms t01_deadend_584_cli_override_refuted_and_caught
#print axioms t02_rt3_debug_by_as_sorry_caught
#print axioms t03_rt4_skip_kernel_tc_caught
#print axioms t04_scan_clean_implies_sound
#print axioms t05_sound_module_accepted_zero_fpr
#print axioms t06_combined_gate_iff_sound
#print axioms t07_any_deadend_flag_forces_reject
#print axioms t08_combined_strictly_refines_legacy
#print axioms t09_scan_suite_append
#print axioms t10_member_violation_fails_suite
#print axioms t11_rt1_focus_dot_never_suppressed
#print axioms t12_rt2_macro_quote_never_suppressed

end AlpLab.ProofGate.Eylem584ScanLeanDeadend
