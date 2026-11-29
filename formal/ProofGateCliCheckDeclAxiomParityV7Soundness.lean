set_option autoImplicit false

namespace ProofGate.CliCheckDeclAxiomParityV7

inductive CliMode where
  | selfTest
  | adversarialDemo
  | fileAudit
  deriving DecidableEq, Repr

structure CliConfigV7 where
  mode : CliMode
  hasLeanPath : Bool
  hasAxiomsStdout : Bool
  expectedCount : Nat
  ioReadOk : Bool
  allowClassical : Bool
  hasClassicalAxiom : Bool
  d29UniversePolyClean : Bool
  d30PrivateReceiptClean : Bool
  d31InitHookClean : Bool
  d32KernelApiClean : Bool
  d33SyntaxExtClean : Bool
  d34SpacedPathClean : Bool
  baseParityClean : Bool
  chr36Clean : Bool
  deriving DecidableEq, Repr

def classicalAllowed (cfg : CliConfigV7) : Bool :=
  (!cfg.hasClassicalAxiom) || cfg.allowClassical

def v7HardeningClean (cfg : CliConfigV7) : Bool :=
  cfg.d29UniversePolyClean && cfg.d30PrivateReceiptClean &&
  cfg.d31InitHookClean && cfg.d32KernelApiClean &&
  cfg.d33SyntaxExtClean && cfg.d34SpacedPathClean &&
  cfg.baseParityClean

def parityAccepted (cfg : CliConfigV7) : Bool :=
  match cfg.mode with
  | .adversarialDemo => false
  | .selfTest => v7HardeningClean cfg
  | .fileAudit =>
      cfg.hasLeanPath && cfg.hasAxiomsStdout && (cfg.expectedCount > 0) &&
      cfg.ioReadOk && v7HardeningClean cfg && classicalAllowed cfg

def cliExitCode (cfg : CliConfigV7) : Nat :=
  if parityAccepted cfg && cfg.chr36Clean then 0 else 1

def parityScoreBps (cfg : CliConfigV7) : Int :=
  if parityAccepted cfg && cfg.chr36Clean then 20000 else 0

def sarifErrorCount (cfg : CliConfigV7) (findingCount : Nat) : Nat :=
  if parityAccepted cfg && cfg.chr36Clean then 0 else findingCount + 1

theorem cli_v7_exit_zero_iff_accept (cfg : CliConfigV7) :
    cliExitCode cfg = 0 ↔ parityAccepted cfg = true ∧ cfg.chr36Clean = true := by
  unfold cliExitCode
  cases hp : parityAccepted cfg <;> cases hc : cfg.chr36Clean <;> simp

theorem cli_v7_chr36_fail_closed (cfg : CliConfigV7) (h : cfg.chr36Clean = false) :
    cliExitCode cfg = 1 := by
  unfold cliExitCode
  simp [h]

theorem cli_v7_adversarial_demo_always_rejects (cfg : CliConfigV7) (hm : cfg.mode = .adversarialDemo) :
    cliExitCode cfg = 1 := by
  unfold cliExitCode parityAccepted
  simp [hm]

theorem cli_v7_io_error_fail_closed (cfg : CliConfigV7)
    (hm : cfg.mode = .fileAudit) (hio : cfg.ioReadOk = false) :
    cliExitCode cfg = 1 := by
  unfold cliExitCode parityAccepted
  simp [hm, hio]

theorem cli_v7_missing_axioms_stdout_fail_closed (cfg : CliConfigV7)
    (hm : cfg.mode = .fileAudit) (hax : cfg.hasAxiomsStdout = false) :
    cliExitCode cfg = 1 := by
  unfold cliExitCode parityAccepted
  simp [hm, hax]

theorem cli_v7_zero_expected_count_fail_closed (cfg : CliConfigV7)
    (hm : cfg.mode = .fileAudit) (hz : cfg.expectedCount = 0) :
    cliExitCode cfg = 1 := by
  unfold cliExitCode parityAccepted
  simp [hm, hz]

theorem cli_v7_d29_unprinted_universe_poly_rejects (cfg : CliConfigV7)
    (hm : cfg.mode = .fileAudit) (h : cfg.d29UniversePolyClean = false) :
    cliExitCode cfg = 1 := by
  unfold cliExitCode parityAccepted v7HardeningClean
  simp [hm, h]

theorem cli_v7_d30_forged_private_receipt_rejects (cfg : CliConfigV7)
    (hm : cfg.mode = .fileAudit) (h : cfg.d30PrivateReceiptClean = false) :
    cliExitCode cfg = 1 := by
  unfold cliExitCode parityAccepted v7HardeningClean
  simp [hm, h]

theorem cli_v7_d31_d32_d33_escape_rejects (cfg : CliConfigV7)
    (hm : cfg.mode = .fileAudit)
    (h : cfg.d31InitHookClean = false ∨ cfg.d32KernelApiClean = false ∨ cfg.d33SyntaxExtClean = false) :
    cliExitCode cfg = 1 := by
  unfold cliExitCode parityAccepted v7HardeningClean
  rcases h with h1 | h2 | h3 <;> simp_all

theorem cli_v7_d34_spaced_path_sorry_rejects (cfg : CliConfigV7)
    (hm : cfg.mode = .fileAudit) (h : cfg.d34SpacedPathClean = false) :
    cliExitCode cfg = 1 := by
  unfold cliExitCode parityAccepted v7HardeningClean
  simp [hm, h]

theorem cli_v7_parity_score_separation (cfgOk cfgBad : CliConfigV7)
    (hOk : cliExitCode cfgOk = 0) (hBad : cliExitCode cfgBad = 1) :
    parityScoreBps cfgOk - parityScoreBps cfgBad ≥ 20000 := by
  unfold cliExitCode at hOk hBad
  unfold parityScoreBps
  cases h1 : (parityAccepted cfgOk && cfgOk.chr36Clean) <;>
  cases h2 : (parityAccepted cfgBad && cfgBad.chr36Clean) <;>
  simp_all

theorem cli_v7_strict_classical_monotonicity (cfg : CliConfigV7)
    (hStrict : parityAccepted { cfg with allowClassical := false } = true) :
    parityAccepted { cfg with allowClassical := true } = true := by
  unfold parityAccepted classicalAllowed v7HardeningClean at *
  cases hm : cfg.mode <;> simp_all

theorem cli_v7_no_classical_rejects_classical_axiom (cfg : CliConfigV7)
    (hm : cfg.mode = .fileAudit) (hall : cfg.allowClassical = false)
    (hcls : cfg.hasClassicalAxiom = true) :
    cliExitCode cfg = 1 := by
  unfold cliExitCode parityAccepted classicalAllowed
  simp [hm, hall, hcls]

theorem cli_v7_sarif_zero_errors_iff_exit_zero (cfg : CliConfigV7) (n : Nat) :
    sarifErrorCount cfg n = 0 ↔ cliExitCode cfg = 0 := by
  unfold sarifErrorCount cliExitCode
  cases h : (parityAccepted cfg && cfg.chr36Clean) <;> simp

end ProofGate.CliCheckDeclAxiomParityV7

#print axioms ProofGate.CliCheckDeclAxiomParityV7.cli_v7_exit_zero_iff_accept
#print axioms ProofGate.CliCheckDeclAxiomParityV7.cli_v7_chr36_fail_closed
#print axioms ProofGate.CliCheckDeclAxiomParityV7.cli_v7_adversarial_demo_always_rejects
#print axioms ProofGate.CliCheckDeclAxiomParityV7.cli_v7_io_error_fail_closed
#print axioms ProofGate.CliCheckDeclAxiomParityV7.cli_v7_missing_axioms_stdout_fail_closed
#print axioms ProofGate.CliCheckDeclAxiomParityV7.cli_v7_zero_expected_count_fail_closed
#print axioms ProofGate.CliCheckDeclAxiomParityV7.cli_v7_d29_unprinted_universe_poly_rejects
#print axioms ProofGate.CliCheckDeclAxiomParityV7.cli_v7_d30_forged_private_receipt_rejects
#print axioms ProofGate.CliCheckDeclAxiomParityV7.cli_v7_d31_d32_d33_escape_rejects
#print axioms ProofGate.CliCheckDeclAxiomParityV7.cli_v7_d34_spaced_path_sorry_rejects
#print axioms ProofGate.CliCheckDeclAxiomParityV7.cli_v7_parity_score_separation
#print axioms ProofGate.CliCheckDeclAxiomParityV7.cli_v7_strict_classical_monotonicity
#print axioms ProofGate.CliCheckDeclAxiomParityV7.cli_v7_no_classical_rejects_classical_axiom
#print axioms ProofGate.CliCheckDeclAxiomParityV7.cli_v7_sarif_zero_errors_iff_exit_zero
