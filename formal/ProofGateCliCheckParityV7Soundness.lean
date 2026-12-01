set_option autoImplicit false

namespace ProofGate.CliCheckParityV7

inductive CliModeV7 where
  | selfTest
  | adversarialDemo
  | fileAudit
  deriving DecidableEq, Repr

structure CliConfigV7 where
  mode : CliModeV7
  hasLeanPath : Bool
  hasAxiomsStdout : Bool
  expectedCount : Nat
  actualCount : Nat
  ioReadOk : Bool
  allowClassical : Bool
  hasClassicalAxiom : Bool
  isPrivateDecl : Bool
  usesPrivateReceipt : Bool
  parityClean : Bool
  chr36Clean : Bool
  deriving DecidableEq, Repr

def classicalAllowedV7 (cfg : CliConfigV7) : Bool :=
  (!cfg.hasClassicalAxiom) || cfg.allowClassical

def privateReceiptValidV7 (cfg : CliConfigV7) : Bool :=
  (!cfg.usesPrivateReceipt) || cfg.isPrivateDecl

def countMatchesV7 (cfg : CliConfigV7) : Bool :=
  (cfg.expectedCount > 0) && (cfg.actualCount == cfg.expectedCount)

def parityAcceptedV7 (cfg : CliConfigV7) : Bool :=
  match cfg.mode with
  | .adversarialDemo => false
  | .selfTest => cfg.parityClean
  | .fileAudit =>
      cfg.hasLeanPath && cfg.hasAxiomsStdout && countMatchesV7 cfg &&
      cfg.ioReadOk && cfg.parityClean && classicalAllowedV7 cfg &&
      privateReceiptValidV7 cfg

def cliExitCodeV7 (cfg : CliConfigV7) : Nat :=
  if parityAcceptedV7 cfg && cfg.chr36Clean then 0 else 1

def parityScoreBpsV7 (cfg : CliConfigV7) : Int :=
  if parityAcceptedV7 cfg && cfg.chr36Clean then 20000 else 0

def sarifErrorCountV7 (cfg : CliConfigV7) (findingCount : Nat) : Nat :=
  if parityAcceptedV7 cfg && cfg.chr36Clean then 0 else findingCount + 1

theorem cli_v7_exit_zero_iff_accept (cfg : CliConfigV7) :
    cliExitCodeV7 cfg = 0 ↔ parityAcceptedV7 cfg = true ∧ cfg.chr36Clean = true := by
  unfold cliExitCodeV7
  cases hp : parityAcceptedV7 cfg <;> cases hc : cfg.chr36Clean <;> simp

theorem cli_v7_chr36_fail_closed (cfg : CliConfigV7) (h : cfg.chr36Clean = false) :
    cliExitCodeV7 cfg = 1 := by
  unfold cliExitCodeV7
  simp [h]

theorem cli_v7_adversarial_demo_always_rejects (cfg : CliConfigV7)
    (hm : cfg.mode = .adversarialDemo) :
    cliExitCodeV7 cfg = 1 := by
  unfold cliExitCodeV7 parityAcceptedV7
  simp [hm]

theorem cli_v7_io_error_fail_closed (cfg : CliConfigV7)
    (hm : cfg.mode = .fileAudit) (hio : cfg.ioReadOk = false) :
    cliExitCodeV7 cfg = 1 := by
  unfold cliExitCodeV7 parityAcceptedV7
  simp [hm, hio]

theorem cli_v7_missing_axioms_stdout_fail_closed (cfg : CliConfigV7)
    (hm : cfg.mode = .fileAudit) (hax : cfg.hasAxiomsStdout = false) :
    cliExitCodeV7 cfg = 1 := by
  unfold cliExitCodeV7 parityAcceptedV7
  simp [hm, hax]

theorem cli_v7_zero_expected_count_fail_closed (cfg : CliConfigV7)
    (hm : cfg.mode = .fileAudit) (hz : cfg.expectedCount = 0) :
    cliExitCodeV7 cfg = 1 := by
  unfold cliExitCodeV7 parityAcceptedV7 countMatchesV7
  simp [hm, hz]

theorem cli_v7_univ_poly_count_mismatch_fail_closed (cfg : CliConfigV7)
    (hm : cfg.mode = .fileAudit) (hne : cfg.actualCount ≠ cfg.expectedCount) :
    cliExitCodeV7 cfg = 1 := by
  unfold cliExitCodeV7 parityAcceptedV7 countMatchesV7
  have hbeq : (cfg.actualCount == cfg.expectedCount) = false := beq_false_of_ne hne
  simp [hm, hbeq]

theorem cli_v7_forged_private_receipt_fail_closed (cfg : CliConfigV7)
    (hm : cfg.mode = .fileAudit)
    (hpub : cfg.isPrivateDecl = false)
    (hprivRec : cfg.usesPrivateReceipt = true) :
    cliExitCodeV7 cfg = 1 := by
  unfold cliExitCodeV7 parityAcceptedV7 privateReceiptValidV7
  simp [hm, hpub, hprivRec]

theorem cli_v7_parity_score_separation (cfgOk cfgBad : CliConfigV7)
    (hOk : cliExitCodeV7 cfgOk = 0) (hBad : cliExitCodeV7 cfgBad = 1) :
    parityScoreBpsV7 cfgOk - parityScoreBpsV7 cfgBad ≥ 20000 := by
  unfold cliExitCodeV7 at hOk hBad
  unfold parityScoreBpsV7
  cases h1 : (parityAcceptedV7 cfgOk && cfgOk.chr36Clean) <;>
  cases h2 : (parityAcceptedV7 cfgBad && cfgBad.chr36Clean) <;>
  simp_all

theorem cli_v7_strict_classical_monotonicity (cfg : CliConfigV7)
    (hStrict : parityAcceptedV7 { cfg with allowClassical := false } = true) :
    parityAcceptedV7 { cfg with allowClassical := true } = true := by
  unfold parityAcceptedV7 classicalAllowedV7 countMatchesV7 privateReceiptValidV7 at *
  cases hm : cfg.mode <;> simp_all

theorem cli_v7_no_classical_rejects_classical_axiom (cfg : CliConfigV7)
    (hm : cfg.mode = .fileAudit) (hall : cfg.allowClassical = false)
    (hcls : cfg.hasClassicalAxiom = true) :
    cliExitCodeV7 cfg = 1 := by
  unfold cliExitCodeV7 parityAcceptedV7 classicalAllowedV7
  simp [hm, hall, hcls]

theorem cli_v7_sarif_zero_errors_iff_exit_zero (cfg : CliConfigV7) (n : Nat) :
    sarifErrorCountV7 cfg n = 0 ↔ cliExitCodeV7 cfg = 0 := by
  unfold sarifErrorCountV7 cliExitCodeV7
  cases h : (parityAcceptedV7 cfg && cfg.chr36Clean) <;> simp

end ProofGate.CliCheckParityV7

#print axioms ProofGate.CliCheckParityV7.cli_v7_exit_zero_iff_accept
#print axioms ProofGate.CliCheckParityV7.cli_v7_chr36_fail_closed
#print axioms ProofGate.CliCheckParityV7.cli_v7_adversarial_demo_always_rejects
#print axioms ProofGate.CliCheckParityV7.cli_v7_io_error_fail_closed
#print axioms ProofGate.CliCheckParityV7.cli_v7_missing_axioms_stdout_fail_closed
#print axioms ProofGate.CliCheckParityV7.cli_v7_zero_expected_count_fail_closed
#print axioms ProofGate.CliCheckParityV7.cli_v7_univ_poly_count_mismatch_fail_closed
#print axioms ProofGate.CliCheckParityV7.cli_v7_forged_private_receipt_fail_closed
#print axioms ProofGate.CliCheckParityV7.cli_v7_parity_score_separation
#print axioms ProofGate.CliCheckParityV7.cli_v7_strict_classical_monotonicity
#print axioms ProofGate.CliCheckParityV7.cli_v7_no_classical_rejects_classical_axiom
#print axioms ProofGate.CliCheckParityV7.cli_v7_sarif_zero_errors_iff_exit_zero
