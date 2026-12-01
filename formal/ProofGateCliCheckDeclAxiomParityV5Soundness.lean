set_option autoImplicit false

namespace ProofGate.CliCheckDeclAxiomParityV5

inductive CliMode where
  | selfTest
  | adversarialDemo
  | fileAudit
  deriving DecidableEq, Repr

structure CliConfig where
  mode : CliMode
  hasLeanPath : Bool
  hasAxiomsStdout : Bool
  expectedCount : Nat
  ioReadOk : Bool
  allowClassical : Bool
  hasClassicalAxiom : Bool
  parityClean : Bool
  chr36Clean : Bool
  deriving DecidableEq, Repr

def classicalAllowed (cfg : CliConfig) : Bool :=
  (!cfg.hasClassicalAxiom) || cfg.allowClassical

def parityAccepted (cfg : CliConfig) : Bool :=
  match cfg.mode with
  | .adversarialDemo => false
  | .selfTest => cfg.parityClean
  | .fileAudit =>
      cfg.hasLeanPath && cfg.hasAxiomsStdout && (cfg.expectedCount > 0) &&
      cfg.ioReadOk && cfg.parityClean && classicalAllowed cfg

def cliExitCode (cfg : CliConfig) : Nat :=
  if parityAccepted cfg && cfg.chr36Clean then 0 else 1

def parityScoreBps (cfg : CliConfig) : Int :=
  if parityAccepted cfg && cfg.chr36Clean then 20000 else 0

def sarifErrorCount (cfg : CliConfig) (findingCount : Nat) : Nat :=
  if parityAccepted cfg && cfg.chr36Clean then 0 else findingCount + 1

theorem cli_exit_zero_iff_accept (cfg : CliConfig) :
    cliExitCode cfg = 0 ↔ parityAccepted cfg = true ∧ cfg.chr36Clean = true := by
  unfold cliExitCode
  cases hp : parityAccepted cfg <;> cases hc : cfg.chr36Clean <;> simp

theorem cli_chr36_fail_closed (cfg : CliConfig) (h : cfg.chr36Clean = false) :
    cliExitCode cfg = 1 := by
  unfold cliExitCode
  simp [h]

theorem cli_adversarial_demo_always_rejects (cfg : CliConfig) (hm : cfg.mode = .adversarialDemo) :
    cliExitCode cfg = 1 := by
  unfold cliExitCode parityAccepted
  simp [hm]

theorem cli_io_error_fail_closed (cfg : CliConfig)
    (hm : cfg.mode = .fileAudit) (hio : cfg.ioReadOk = false) :
    cliExitCode cfg = 1 := by
  unfold cliExitCode parityAccepted
  simp [hm, hio]

theorem cli_missing_axioms_stdout_fail_closed (cfg : CliConfig)
    (hm : cfg.mode = .fileAudit) (hax : cfg.hasAxiomsStdout = false) :
    cliExitCode cfg = 1 := by
  unfold cliExitCode parityAccepted
  simp [hm, hax]

theorem cli_zero_expected_count_fail_closed (cfg : CliConfig)
    (hm : cfg.mode = .fileAudit) (hz : cfg.expectedCount = 0) :
    cliExitCode cfg = 1 := by
  unfold cliExitCode parityAccepted
  simp [hm, hz]

theorem cli_parity_score_separation (cfgOk cfgBad : CliConfig)
    (hOk : cliExitCode cfgOk = 0) (hBad : cliExitCode cfgBad = 1) :
    parityScoreBps cfgOk - parityScoreBps cfgBad ≥ 20000 := by
  unfold cliExitCode at hOk hBad
  unfold parityScoreBps
  cases h1 : (parityAccepted cfgOk && cfgOk.chr36Clean) <;>
  cases h2 : (parityAccepted cfgBad && cfgBad.chr36Clean) <;>
  simp_all

theorem cli_strict_classical_monotonicity (cfg : CliConfig)
    (hStrict : parityAccepted { cfg with allowClassical := false } = true) :
    parityAccepted { cfg with allowClassical := true } = true := by
  unfold parityAccepted classicalAllowed at *
  cases hm : cfg.mode <;> simp_all

theorem cli_no_classical_rejects_classical_axiom (cfg : CliConfig)
    (hm : cfg.mode = .fileAudit) (hall : cfg.allowClassical = false)
    (hcls : cfg.hasClassicalAxiom = true) :
    cliExitCode cfg = 1 := by
  unfold cliExitCode parityAccepted classicalAllowed
  simp [hm, hall, hcls]

theorem cli_sarif_zero_errors_iff_exit_zero (cfg : CliConfig) (n : Nat) :
    sarifErrorCount cfg n = 0 ↔ cliExitCode cfg = 0 := by
  unfold sarifErrorCount cliExitCode
  cases h : (parityAccepted cfg && cfg.chr36Clean) <;> simp

end ProofGate.CliCheckDeclAxiomParityV5

#print axioms ProofGate.CliCheckDeclAxiomParityV5.cli_exit_zero_iff_accept
#print axioms ProofGate.CliCheckDeclAxiomParityV5.cli_chr36_fail_closed
#print axioms ProofGate.CliCheckDeclAxiomParityV5.cli_adversarial_demo_always_rejects
#print axioms ProofGate.CliCheckDeclAxiomParityV5.cli_io_error_fail_closed
#print axioms ProofGate.CliCheckDeclAxiomParityV5.cli_missing_axioms_stdout_fail_closed
#print axioms ProofGate.CliCheckDeclAxiomParityV5.cli_zero_expected_count_fail_closed
#print axioms ProofGate.CliCheckDeclAxiomParityV5.cli_parity_score_separation
#print axioms ProofGate.CliCheckDeclAxiomParityV5.cli_strict_classical_monotonicity
#print axioms ProofGate.CliCheckDeclAxiomParityV5.cli_no_classical_rejects_classical_axiom
#print axioms ProofGate.CliCheckDeclAxiomParityV5.cli_sarif_zero_errors_iff_exit_zero
