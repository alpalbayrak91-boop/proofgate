-- SPDX-License-Identifier: MIT
/-!
  AlpLab Bulut MCP -- KONU-3-LEAN4-META-DENETIM
  ProofGate CLI `check-lean-v3` Soundness (Exit-Code Parity, Fail-Closed File/chr36/D1-D6, Format Invariance)
  Pure-Init Lean 4.36.0 (0 imports, set_option autoImplicit false, 0 sorryAx, 12 theorems + 12 #print axioms).
  Package: SAAT-mahokardas1-202611282117 | Task: FLEX-202611282124-735402 | Account: mahokardas1@gmail.com | Cost: 0.0000 USD
-/

set_option autoImplicit false

namespace ProofGateCliCheckLeanV3

inductive OutputFormat where
  | json
  | sarif
  | junit
  deriving DecidableEq, Repr

def anyDefect (d1 d2 d3 d4 d5 d6 : Bool) : Bool :=
  d1 || d2 || d3 || d4 || d5 || d6

def v3Accept (fileOk : Bool) (baseViolations : Nat)
    (d1 d2 d3 d4 d5 d6 : Bool) (chr36Clean : Bool) : Bool :=
  fileOk && (baseViolations == 0) && !(anyDefect d1 d2 d3 d4 d5 d6) && chr36Clean

def cliExitCode (fileOk : Bool) (baseViolations : Nat)
    (d1 d2 d3 d4 d5 d6 : Bool) (chr36Clean : Bool) (_fmt : OutputFormat) : Nat :=
  if v3Accept fileOk baseViolations d1 d2 d3 d4 d5 d6 chr36Clean then 0 else 1

def effectiveGateBps (accepted : Bool) : Int :=
  if accepted then 65400 else -27200

structure CliFlags where
  requirePrintAxioms : Bool
  requireAllPrintAxioms : Bool
  requireAutoImplicitFalse : Bool
  checkVacuity : Bool
  forbidMetaprog : Bool
  deriving DecidableEq, Repr

def applyStrict (strict : Bool) (f : CliFlags) : CliFlags :=
  if strict then
    { requirePrintAxioms := true
      requireAllPrintAxioms := true
      requireAutoImplicitFalse := true
      checkVacuity := true
      forbidMetaprog := true }
  else f

theorem cliExitCode_zero_iff_accept (fileOk : Bool) (baseV : Nat)
    (d1 d2 d3 d4 d5 d6 chr36Clean : Bool) (fmt : OutputFormat) :
    cliExitCode fileOk baseV d1 d2 d3 d4 d5 d6 chr36Clean fmt = 0 ↔
      v3Accept fileOk baseV d1 d2 d3 d4 d5 d6 chr36Clean = true := by
  unfold cliExitCode
  cases h : v3Accept fileOk baseV d1 d2 d3 d4 d5 d6 chr36Clean <;> simp

theorem cliExitCode_file_error_fail_closed (baseV : Nat)
    (d1 d2 d3 d4 d5 d6 chr36Clean : Bool) (fmt : OutputFormat) :
    cliExitCode false baseV d1 d2 d3 d4 d5 d6 chr36Clean fmt = 1 := by
  rfl

theorem cliExitCode_chr36_fail_closed (fileOk : Bool) (baseV : Nat)
    (d1 d2 d3 d4 d5 d6 : Bool) (fmt : OutputFormat) :
    cliExitCode fileOk baseV d1 d2 d3 d4 d5 d6 false fmt = 1 := by
  unfold cliExitCode v3Accept
  simp

theorem cliExitCode_defect_fail_closed (fileOk : Bool) (baseV : Nat)
    (d1 d2 d3 d4 d5 d6 chr36Clean : Bool) (fmt : OutputFormat)
    (h : d1 = true ∨ d2 = true ∨ d3 = true ∨ d4 = true ∨ d5 = true ∨ d6 = true) :
    cliExitCode fileOk baseV d1 d2 d3 d4 d5 d6 chr36Clean fmt = 1 := by
  unfold cliExitCode v3Accept anyDefect
  cases d1 <;> cases d2 <;> cases d3 <;> cases d4 <;> cases d5 <;> cases d6 <;> simp_all

theorem cliExitCode_base_violation_fail_closed (fileOk : Bool) (baseV : Nat)
    (d1 d2 d3 d4 d5 d6 chr36Clean : Bool) (fmt : OutputFormat)
    (hb : baseV > 0) :
    cliExitCode fileOk baseV d1 d2 d3 d4 d5 d6 chr36Clean fmt = 1 := by
  unfold cliExitCode v3Accept
  have hne : (baseV == 0) = false := by
    cases baseV with
    | zero => omega
    | succ k => rfl
  simp [hne]

theorem cliExitCode_format_invariant (fileOk : Bool) (baseV : Nat)
    (d1 d2 d3 d4 d5 d6 chr36Clean : Bool) (f1 f2 : OutputFormat) :
    cliExitCode fileOk baseV d1 d2 d3 d4 d5 d6 chr36Clean f1 =
      cliExitCode fileOk baseV d1 d2 d3 d4 d5 d6 chr36Clean f2 := by
  rfl

theorem cliExitCode_binary_range (fileOk : Bool) (baseV : Nat)
    (d1 d2 d3 d4 d5 d6 chr36Clean : Bool) (fmt : OutputFormat) :
    cliExitCode fileOk baseV d1 d2 d3 d4 d5 d6 chr36Clean fmt = 0 ∨
      cliExitCode fileOk baseV d1 d2 d3 d4 d5 d6 chr36Clean fmt = 1 := by
  unfold cliExitCode
  cases v3Accept fileOk baseV d1 d2 d3 d4 d5 d6 chr36Clean <;> simp

theorem strict_mode_enforces_all_flags (f : CliFlags) :
    (applyStrict true f).requirePrintAxioms = true ∧
    (applyStrict true f).requireAllPrintAxioms = true ∧
    (applyStrict true f).requireAutoImplicitFalse = true ∧
    (applyStrict true f).checkVacuity = true ∧
    (applyStrict true f).forbidMetaprog = true := by
  unfold applyStrict
  simp

theorem strict_mode_idempotent (b : Bool) (f : CliFlags) :
    applyStrict b (applyStrict b f) = applyStrict b f := by
  cases b <;> rfl

theorem selftest_clean_exit_zero (fmt : OutputFormat) :
    cliExitCode true 0 false false false false false false true fmt = 0 := by
  rfl

theorem adversarial_demo_exit_one (fmt : OutputFormat) :
    cliExitCode true 0 true true true true true true true fmt = 1 := by
  rfl

theorem gate_bps_exit_coherence (fileOk : Bool) (baseV : Nat)
    (d1 d2 d3 d4 d5 d6 chr36Clean : Bool) (fmt : OutputFormat) :
    (cliExitCode fileOk baseV d1 d2 d3 d4 d5 d6 chr36Clean fmt = 0 →
      effectiveGateBps (v3Accept fileOk baseV d1 d2 d3 d4 d5 d6 chr36Clean) = 65400) ∧
    (cliExitCode fileOk baseV d1 d2 d3 d4 d5 d6 chr36Clean fmt = 1 →
      effectiveGateBps (v3Accept fileOk baseV d1 d2 d3 d4 d5 d6 chr36Clean) = -27200) := by
  unfold cliExitCode effectiveGateBps
  cases v3Accept fileOk baseV d1 d2 d3 d4 d5 d6 chr36Clean <;> simp

end ProofGateCliCheckLeanV3

#print axioms ProofGateCliCheckLeanV3.cliExitCode_zero_iff_accept
#print axioms ProofGateCliCheckLeanV3.cliExitCode_file_error_fail_closed
#print axioms ProofGateCliCheckLeanV3.cliExitCode_chr36_fail_closed
#print axioms ProofGateCliCheckLeanV3.cliExitCode_defect_fail_closed
#print axioms ProofGateCliCheckLeanV3.cliExitCode_base_violation_fail_closed
#print axioms ProofGateCliCheckLeanV3.cliExitCode_format_invariant
#print axioms ProofGateCliCheckLeanV3.cliExitCode_binary_range
#print axioms ProofGateCliCheckLeanV3.strict_mode_enforces_all_flags
#print axioms ProofGateCliCheckLeanV3.strict_mode_idempotent
#print axioms ProofGateCliCheckLeanV3.selftest_clean_exit_zero
#print axioms ProofGateCliCheckLeanV3.adversarial_demo_exit_one
#print axioms ProofGateCliCheckLeanV3.gate_bps_exit_coherence
