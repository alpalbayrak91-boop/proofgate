-- SPDX-FileCopyrightText: 2026 AlpLab Contributors
-- SPDX-License-Identifier: MIT
-- EYLEM-584-11301750: Formal Soundness of Static Lean Dead-End Pre-Audit Scanner
-- Closes DEADEND-K3-LEAN436-CLI-WAE-FILE-OVERRIDE-20261124 in Pure-Init Lean 4.36.0.
-- Compilation: lean --trust=0 -DwarningAsError=true formal/Eylem584ScanLeanDeadendSoundness.lean

set_option autoImplicit false
set_option warningAsError true

namespace AlpLab.ProofGate.Eylem584ScanLeanDeadend

/-- Abstract model of a Lean 4 source module under CLI `-DwarningAsError=true`.
    - `hasWaeFalse`: file contains `set_option warningAsError false` (or `weak.`/meta override)
    - `hasWarnSorryFalse`: file contains `set_option warn.sorry false`
    - `hasListedSorry`: a theorem in `expected_theorems` uses `sorry`/`sorryAx`/`admit`
    - `hasUnlistedSorry`: an auxiliary/unlisted declaration uses `sorry`/`sorryAx`/`admit`
    - `hasCustomAxiom`: file declares `axiom ...` or `Declaration.axiomDecl`
    - `lexicallyValid`: all comments, strings, and guillemets close cleanly without BiDi escapes -/
structure ModuleAuditState where
  hasWaeFalse : Bool
  hasWarnSorryFalse : Bool
  hasListedSorry : Bool
  hasUnlistedSorry : Bool
  hasCustomAxiom : Bool
  lexicallyValid : Bool
  deriving DecidableEq, Repr

/-- True iff the module contains any `sorry`/`sorryAx`/`admit` token anywhere. -/
def anySorry (m : ModuleAuditState) : Bool :=
  m.hasListedSorry || m.hasUnlistedSorry

/-- Semantic ground-truth soundness: lexically valid, zero sorry anywhere, zero custom axioms,
    and zero warning-suppression overrides. -/
def isSoundModule (m : ModuleAuditState) : Bool :=
  m.lexicallyValid &&
  (!m.hasWaeFalse) &&
  (!m.hasWarnSorryFalse) &&
  (!anySorry m) &&
  (!m.hasCustomAxiom)

/-- Model of `lean --trust=0 -DwarningAsError=true` exit code == 0:
    Any `sorry` emits a compiler warning unless `warn.sorry` is disabled;
    that warning becomes a fatal error iff `cliWae = true` AND `hasWaeFalse = false`. -/
def compilerEmitsSorryWarning (m : ModuleAuditState) : Bool :=
  anySorry m && (!m.hasWarnSorryFalse)

def compilerExitZero (cliWae : Bool) (m : ModuleAuditState) : Bool :=
  m.lexicallyValid && (!(compilerEmitsSorryWarning m && cliWae && (!m.hasWaeFalse)))

/-- Legacy subset-only `#print axioms` auditor that checks only `expected_theorems`. -/
def legacySubsetAuditPass (cliWae : Bool) (m : ModuleAuditState) : Bool :=
  compilerExitZero cliWae m && (!m.hasListedSorry) && (!m.hasCustomAxiom)

/-- Static pre-gate `scripts/scan_lean_deadend.py` (`clean == true`). -/
def scanLeanDeadendClean (m : ModuleAuditState) : Bool :=
  m.lexicallyValid &&
  (!m.hasWaeFalse) &&
  (!m.hasWarnSorryFalse) &&
  (!m.hasListedSorry) &&
  (!m.hasUnlistedSorry) &&
  (!m.hasCustomAxiom)

/-- Combined ProofGate pre-scan + compiler gate. -/
def combinedGateAccept (cliWae : Bool) (m : ModuleAuditState) : Bool :=
  scanLeanDeadendClean m && compilerExitZero cliWae m

/-- Suite-level directory scan (`all` over scanned `.lean` files). -/
def scanSuiteClean : List ModuleAuditState → Bool
  | [] => true
  | m :: ms => scanLeanDeadendClean m && scanSuiteClean ms

/-- Canonical witness of DEADEND-K3-LEAN436-CLI-WAE-FILE-OVERRIDE-20261124:
    `set_option warningAsError false` + unlisted `theorem sneak : True := by sorry`. -/
def sneakOverrideWitness : ModuleAuditState :=
  { hasWaeFalse := true
    hasWarnSorryFalse := false
    hasListedSorry := false
    hasUnlistedSorry := true
    hasCustomAxiom := false
    lexicallyValid := true }

/-- T01: Constructive refutation of CLI-only `-DwarningAsError=true` + subset receipt check:
    `sneakOverrideWitness` exits 0 and passes legacy subset check while unsound (`anySorry = true`),
    whereas `scanLeanDeadendClean` rejects it (`false`). -/
theorem t01_deadend_584_cli_override_refuted_and_caught :
    compilerExitZero true sneakOverrideWitness = true ∧
    legacySubsetAuditPass true sneakOverrideWitness = true ∧
    isSoundModule sneakOverrideWitness = false ∧
    scanLeanDeadendClean sneakOverrideWitness = false := by
  simp [sneakOverrideWitness, compilerExitZero, compilerEmitsSorryWarning,
        anySorry, legacySubsetAuditPass, isSoundModule, scanLeanDeadendClean]

/-- T02: Universal soundness of `scanLeanDeadendClean` — for every module state `m`,
    passing the static dead-end scanner implies `isSoundModule m = true`. -/
theorem t02_scan_clean_implies_sound (m : ModuleAuditState)
    (h : scanLeanDeadendClean m = true) :
    isSoundModule m = true := by
  cases m with
  | mk wae ws ls us ax lex =>
    cases wae <;> cases ws <;> cases ls <;> cases us <;> cases ax <;> cases lex <;>
      simp_all [scanLeanDeadendClean, isSoundModule, anySorry]

/-- T03: Universal zero-false-positive completeness on sound modules — every module
    satisfying `isSoundModule m = true` passes both `scanLeanDeadendClean` and `combinedGateAccept`. -/
theorem t03_sound_module_accepted_zero_fpr (cliWae : Bool) (m : ModuleAuditState)
    (h : isSoundModule m = true) :
    scanLeanDeadendClean m = true ∧ combinedGateAccept cliWae m = true := by
  cases m with
  | mk wae ws ls us ax lex =>
    cases cliWae <;> cases wae <;> cases ws <;> cases ls <;> cases us <;> cases ax <;> cases lex <;>
      simp_all [isSoundModule, scanLeanDeadendClean, combinedGateAccept,
                compilerExitZero, compilerEmitsSorryWarning, anySorry]

/-- T04: Exact equivalence between `combinedGateAccept true m` and `isSoundModule m`. -/
theorem t04_combined_gate_iff_sound (m : ModuleAuditState) :
    combinedGateAccept true m = true ↔ isSoundModule m = true := by
  constructor
  · intro hc
    unfold combinedGateAccept at hc
    cases hscan : scanLeanDeadendClean m with
    | false => simp [hscan] at hc
    | true => exact t02_scan_clean_implies_sound m hscan
  · intro hs
    exact (t03_sound_module_accepted_zero_fpr true m hs).2

/-- T05: Any `set_option warningAsError false`, `warn.sorry false`, `sorry`, or `axiom`
    unconditionally forces `scanLeanDeadendClean m = false`. -/
theorem t05_any_deadend_flag_forces_reject (m : ModuleAuditState)
    (h : m.hasWaeFalse = true ∨ m.hasWarnSorryFalse = true ∨
         anySorry m = true ∨ m.hasCustomAxiom = true ∨ m.lexicallyValid = false) :
    scanLeanDeadendClean m = false := by
  cases m with
  | mk wae ws ls us ax lex =>
    cases wae <;> cases ws <;> cases ls <;> cases us <;> cases ax <;> cases lex <;>
      simp_all [scanLeanDeadendClean, anySorry]

/-- T06: Multi-file suite monotonicity — appending a file preserves cleanliness iff both pass. -/
theorem t06_scan_suite_append (xs ys : List ModuleAuditState) :
    scanSuiteClean (xs ++ ys) = (scanSuiteClean xs && scanSuiteClean ys) := by
  induction xs with
  | nil => simp [scanSuiteClean]
  | cons x rest ih =>
    simp [scanSuiteClean, ih, Bool.and_assoc]

/-- T07: If any member of a scanned directory fails `scanLeanDeadendClean`,
    the entire suite fails closed (`scanSuiteClean = false`). -/
theorem t07_member_violation_fails_suite (m : ModuleAuditState) (ms : List ModuleAuditState)
    (hmem : m ∈ ms) (hbad : scanLeanDeadendClean m = false) :
    scanSuiteClean ms = false := by
  induction ms with
  | nil => cases hmem
  | cons head tail ih =>
    cases hmem with
    | head => simp [scanSuiteClean, hbad]
    | tail _ htail =>
      have hrest : scanSuiteClean tail = false := ih htail
      simp [scanSuiteClean, hrest]

#print axioms t01_deadend_584_cli_override_refuted_and_caught
#print axioms t02_scan_clean_implies_sound
#print axioms t03_sound_module_accepted_zero_fpr
#print axioms t04_combined_gate_iff_sound
#print axioms t05_any_deadend_flag_forces_reject
#print axioms t06_scan_suite_append
#print axioms t07_member_violation_fails_suite

end AlpLab.ProofGate.Eylem584ScanLeanDeadend
