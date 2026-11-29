set_option autoImplicit false

namespace ProofGate.CliCheckParityV8

inductive CliModeV8 where
  | selfTest
  | adversarialDemo
  | fileAudit
  deriving DecidableEq, Repr

structure CliConfigV8 where
  mode : CliModeV8
  hasLeanPath : Bool
  hasAxiomsStdout : Bool
  expectedCount : Nat
  actualCount : Nat
  ioReadOk : Bool
  allowClassical : Bool
  hasClassicalAxiom : Bool
  strictPhantom : Bool
  d35Raw0Safe : Bool
  d36NonBolSyntaxSafe : Bool
  d37BareKernelApiSafe : Bool
  d38GuardDbgTraceSafe : Bool
  d39MultiColonReceiptParsed : Bool
  d40PhantomAxiomClean : Bool
  parityClean : Bool
  chr36Clean : Bool
  deriving DecidableEq, Repr

def classicalAllowedV8 (cfg : CliConfigV8) : Bool :=
  (!cfg.hasClassicalAxiom) || cfg.allowClassical

def countMatchesV8 (cfg : CliConfigV8) : Bool :=
  (cfg.expectedCount > 0) && (cfg.actualCount == cfg.expectedCount)

def d35ToD40SafeV8 (cfg : CliConfigV8) : Bool :=
  cfg.d35Raw0Safe && cfg.d36NonBolSyntaxSafe && cfg.d37BareKernelApiSafe &&
  cfg.d38GuardDbgTraceSafe && cfg.d39MultiColonReceiptParsed && cfg.d40PhantomAxiomClean

def parityAcceptedV8 (cfg : CliConfigV8) : Bool :=
  match cfg.mode with
  | .adversarialDemo => false
  | .selfTest => cfg.parityClean && d35ToD40SafeV8 cfg
  | .fileAudit =>
      cfg.hasLeanPath && cfg.hasAxiomsStdout && countMatchesV8 cfg &&
      cfg.ioReadOk && cfg.parityClean && classicalAllowedV8 cfg &&
      d35ToD40SafeV8 cfg

def cliExitCodeV8 (cfg : CliConfigV8) : Nat :=
  if parityAcceptedV8 cfg && cfg.chr36Clean then 0 else 1

def parityScoreBpsV8 (cfg : CliConfigV8) : Int :=
  if parityAcceptedV8 cfg && cfg.chr36Clean then 20000 else 0

def sarifErrorCountV8 (cfg : CliConfigV8) (findingCount : Nat) : Nat :=
  if parityAcceptedV8 cfg && cfg.chr36Clean then 0 else findingCount + 1

theorem cli_v8_exit_zero_iff_accept (cfg : CliConfigV8) :
    cliExitCodeV8 cfg = 0 ↔ parityAcceptedV8 cfg = true ∧ cfg.chr36Clean = true := by
  unfold cliExitCodeV8
  cases hp : parityAcceptedV8 cfg <;> cases hc : cfg.chr36Clean <;> simp

theorem cli_v8_chr36_fail_closed (cfg : CliConfigV8) (h : cfg.chr36Clean = false) :
    cliExitCodeV8 cfg = 1 := by
  unfold cliExitCodeV8
  simp [h]

theorem cli_v8_adversarial_demo_always_rejects (cfg : CliConfigV8)
    (hm : cfg.mode = .adversarialDemo) :
    cliExitCodeV8 cfg = 1 := by
  unfold cliExitCodeV8 parityAcceptedV8
  simp [hm]

theorem cli_v8_io_error_fail_closed (cfg : CliConfigV8)
    (hm : cfg.mode = .fileAudit) (hio : cfg.ioReadOk = false) :
    cliExitCodeV8 cfg = 1 := by
  unfold cliExitCodeV8 parityAcceptedV8
  simp [hm, hio]

theorem cli_v8_missing_lean_path_fail_closed (cfg : CliConfigV8)
    (hm : cfg.mode = .fileAudit) (hp : cfg.hasLeanPath = false) :
    cliExitCodeV8 cfg = 1 := by
  unfold cliExitCodeV8 parityAcceptedV8
  simp [hm, hp]

theorem cli_v8_missing_axioms_stdout_fail_closed (cfg : CliConfigV8)
    (hm : cfg.mode = .fileAudit) (hax : cfg.hasAxiomsStdout = false) :
    cliExitCodeV8 cfg = 1 := by
  unfold cliExitCodeV8 parityAcceptedV8
  simp [hm, hax]

theorem cli_v8_zero_expected_count_fail_closed (cfg : CliConfigV8)
    (hm : cfg.mode = .fileAudit) (hz : cfg.expectedCount = 0) :
    cliExitCodeV8 cfg = 1 := by
  unfold cliExitCodeV8 parityAcceptedV8 countMatchesV8
  simp [hm, hz]

theorem cli_v8_count_mismatch_fail_closed (cfg : CliConfigV8)
    (hm : cfg.mode = .fileAudit) (hne : cfg.actualCount ≠ cfg.expectedCount) :
    cliExitCodeV8 cfg = 1 := by
  unfold cliExitCodeV8 parityAcceptedV8 countMatchesV8
  have hbeq : (cfg.actualCount == cfg.expectedCount) = false := beq_false_of_ne hne
  simp [hm, hbeq]

theorem cli_v8_d35_raw0_desync_fail_closed (cfg : CliConfigV8)
    (hm : cfg.mode = .fileAudit) (h35 : cfg.d35Raw0Safe = false) :
    cliExitCodeV8 cfg = 1 := by
  unfold cliExitCodeV8 parityAcceptedV8 d35ToD40SafeV8
  simp [hm, h35]

theorem cli_v8_d36_nonbol_syntax_fail_closed (cfg : CliConfigV8)
    (hm : cfg.mode = .fileAudit) (h36 : cfg.d36NonBolSyntaxSafe = false) :
    cliExitCodeV8 cfg = 1 := by
  unfold cliExitCodeV8 parityAcceptedV8 d35ToD40SafeV8
  simp [hm, h36]

theorem cli_v8_d37_bare_kernel_api_fail_closed (cfg : CliConfigV8)
    (hm : cfg.mode = .fileAudit) (h37 : cfg.d37BareKernelApiSafe = false) :
    cliExitCodeV8 cfg = 1 := by
  unfold cliExitCodeV8 parityAcceptedV8 d35ToD40SafeV8
  simp [hm, h37]

theorem cli_v8_d38_guard_dbg_trace_fail_closed (cfg : CliConfigV8)
    (hm : cfg.mode = .fileAudit) (h38 : cfg.d38GuardDbgTraceSafe = false) :
    cliExitCodeV8 cfg = 1 := by
  unfold cliExitCodeV8 parityAcceptedV8 d35ToD40SafeV8
  simp [hm, h38]

theorem cli_v8_d39_unparsed_multicolon_receipt_fail_closed (cfg : CliConfigV8)
    (hm : cfg.mode = .fileAudit) (h39 : cfg.d39MultiColonReceiptParsed = false) :
    cliExitCodeV8 cfg = 1 := by
  unfold cliExitCodeV8 parityAcceptedV8 d35ToD40SafeV8
  simp [hm, h39]

theorem cli_v8_d40_phantom_sorry_fail_closed_even_non_strict (cfg : CliConfigV8)
    (hm : cfg.mode = .fileAudit) (_hns : cfg.strictPhantom = false)
    (h40 : cfg.d40PhantomAxiomClean = false) :
    cliExitCodeV8 cfg = 1 := by
  unfold cliExitCodeV8 parityAcceptedV8 d35ToD40SafeV8
  simp [hm, h40]

theorem cli_v8_parity_score_separation (cfgOk cfgBad : CliConfigV8)
    (hOk : cliExitCodeV8 cfgOk = 0) (hBad : cliExitCodeV8 cfgBad = 1) :
    parityScoreBpsV8 cfgOk - parityScoreBpsV8 cfgBad ≥ 20000 := by
  unfold cliExitCodeV8 at hOk hBad
  unfold parityScoreBpsV8
  cases h1 : (parityAcceptedV8 cfgOk && cfgOk.chr36Clean) <;>
  cases h2 : (parityAcceptedV8 cfgBad && cfgBad.chr36Clean) <;>
  simp_all

theorem cli_v8_sarif_zero_errors_iff_exit_zero (cfg : CliConfigV8) (n : Nat) :
    sarifErrorCountV8 cfg n = 0 ↔ cliExitCodeV8 cfg = 0 := by
  unfold sarifErrorCountV8 cliExitCodeV8
  cases h : (parityAcceptedV8 cfg && cfg.chr36Clean) <;> simp

end ProofGate.CliCheckParityV8

#print axioms ProofGate.CliCheckParityV8.cli_v8_exit_zero_iff_accept
#print axioms ProofGate.CliCheckParityV8.cli_v8_chr36_fail_closed
#print axioms ProofGate.CliCheckParityV8.cli_v8_adversarial_demo_always_rejects
#print axioms ProofGate.CliCheckParityV8.cli_v8_io_error_fail_closed
#print axioms ProofGate.CliCheckParityV8.cli_v8_missing_lean_path_fail_closed
#print axioms ProofGate.CliCheckParityV8.cli_v8_missing_axioms_stdout_fail_closed
#print axioms ProofGate.CliCheckParityV8.cli_v8_zero_expected_count_fail_closed
#print axioms ProofGate.CliCheckParityV8.cli_v8_count_mismatch_fail_closed
#print axioms ProofGate.CliCheckParityV8.cli_v8_d35_raw0_desync_fail_closed
#print axioms ProofGate.CliCheckParityV8.cli_v8_d36_nonbol_syntax_fail_closed
#print axioms ProofGate.CliCheckParityV8.cli_v8_d37_bare_kernel_api_fail_closed
#print axioms ProofGate.CliCheckParityV8.cli_v8_d38_guard_dbg_trace_fail_closed
#print axioms ProofGate.CliCheckParityV8.cli_v8_d39_unparsed_multicolon_receipt_fail_closed
#print axioms ProofGate.CliCheckParityV8.cli_v8_d40_phantom_sorry_fail_closed_even_non_strict
#print axioms ProofGate.CliCheckParityV8.cli_v8_parity_score_separation
#print axioms ProofGate.CliCheckParityV8.cli_v8_sarif_zero_errors_iff_exit_zero
