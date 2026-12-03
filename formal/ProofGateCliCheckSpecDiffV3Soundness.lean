-- SPDX-License-Identifier: MIT
set_option autoImplicit false

namespace ProofGate.CliCheckSpecDiffV3

inductive CliMode where
  | selfTest
  | adversarialDemo
  | fileAudit
  deriving DecidableEq, Repr

structure CliConfig where
  mode : CliMode
  hasBasePath : Bool
  hasHeadPath : Bool
  ioReadOk : Bool
  gateVerdictFaithful : Bool
  reasonsEmpty : Bool
  gateBps : Int
  chr36Clean : Bool
  deriving DecidableEq, Repr

def gateClean (cfg : CliConfig) : Bool :=
  cfg.gateVerdictFaithful && cfg.reasonsEmpty && decide (5400 ≤ cfg.gateBps)

def cliAccepted (cfg : CliConfig) : Bool :=
  match cfg.mode with
  | .adversarialDemo => false
  | .selfTest => gateClean cfg
  | .fileAudit =>
      cfg.hasBasePath && cfg.hasHeadPath && cfg.ioReadOk && gateClean cfg

def cliExitCode (cfg : CliConfig) : Nat :=
  if cliAccepted cfg && cfg.chr36Clean then 0 else 1

def sarifErrorCount (cfg : CliConfig) (findingCount : Nat) : Nat :=
  if cliAccepted cfg && cfg.chr36Clean then 0 else findingCount + 1

theorem cli_exit_zero_iff_accept (cfg : CliConfig) :
    cliExitCode cfg = 0 ↔ cliAccepted cfg = true ∧ cfg.chr36Clean = true := by
  unfold cliExitCode
  cases ha : cliAccepted cfg <;> cases hc : cfg.chr36Clean <;> simp

theorem cli_chr36_fail_closed (cfg : CliConfig) (h : cfg.chr36Clean = false) :
    cliExitCode cfg = 1 := by
  unfold cliExitCode
  simp [h]

theorem cli_adversarial_demo_always_rejects (cfg : CliConfig)
    (hm : cfg.mode = .adversarialDemo) :
    cliExitCode cfg = 1 := by
  unfold cliExitCode cliAccepted
  simp [hm]

theorem cli_missing_base_path_fail_closed (cfg : CliConfig)
    (hm : cfg.mode = .fileAudit) (hb : cfg.hasBasePath = false) :
    cliExitCode cfg = 1 := by
  unfold cliExitCode cliAccepted
  simp [hm, hb]

theorem cli_missing_head_path_fail_closed (cfg : CliConfig)
    (hm : cfg.mode = .fileAudit) (hh : cfg.hasHeadPath = false) :
    cliExitCode cfg = 1 := by
  unfold cliExitCode cliAccepted
  simp [hm, hh]

theorem cli_io_error_fail_closed (cfg : CliConfig)
    (hm : cfg.mode = .fileAudit) (hio : cfg.ioReadOk = false) :
    cliExitCode cfg = 1 := by
  unfold cliExitCode cliAccepted
  simp [hm, hio]

theorem cli_nonempty_reasons_rejects (cfg : CliConfig)
    (hr : cfg.reasonsEmpty = false) :
    cliExitCode cfg = 1 := by
  unfold cliExitCode cliAccepted gateClean
  cases hm : cfg.mode <;> simp [hr]

theorem cli_low_gate_bps_rejects (cfg : CliConfig)
    (hlow : cfg.gateBps < 5400) :
    cliExitCode cfg = 1 := by
  have hnot : decide (5400 ≤ cfg.gateBps) = false := by
    apply decide_eq_false
    omega
  unfold cliExitCode cliAccepted gateClean
  cases hm : cfg.mode <;> simp [hnot]

theorem cli_accept_implies_bps_separation (cfg : CliConfig)
    (hOk : cliExitCode cfg = 0) :
    cfg.gateBps - (-27200) ≥ 32600 := by
  have hacc : cliAccepted cfg = true := (cli_exit_zero_iff_accept cfg).mp hOk |>.1
  have hgc : gateClean cfg = true := by
    unfold cliAccepted at hacc
    cases hm : cfg.mode <;> simp_all
  unfold gateClean at hgc
  have hdec : decide (5400 ≤ cfg.gateBps) = true := by
    simp only [Bool.and_eq_true] at hgc
    exact hgc.2
  have hge : 5400 ≤ cfg.gateBps := of_decide_eq_true hdec
  omega

theorem cli_sarif_zero_errors_iff_exit_zero (cfg : CliConfig) (n : Nat) :
    sarifErrorCount cfg n = 0 ↔ cliExitCode cfg = 0 := by
  unfold sarifErrorCount cliExitCode
  cases h : (cliAccepted cfg && cfg.chr36Clean) <;> simp

end ProofGate.CliCheckSpecDiffV3

#print axioms ProofGate.CliCheckSpecDiffV3.cli_exit_zero_iff_accept
#print axioms ProofGate.CliCheckSpecDiffV3.cli_chr36_fail_closed
#print axioms ProofGate.CliCheckSpecDiffV3.cli_adversarial_demo_always_rejects
#print axioms ProofGate.CliCheckSpecDiffV3.cli_missing_base_path_fail_closed
#print axioms ProofGate.CliCheckSpecDiffV3.cli_missing_head_path_fail_closed
#print axioms ProofGate.CliCheckSpecDiffV3.cli_io_error_fail_closed
#print axioms ProofGate.CliCheckSpecDiffV3.cli_nonempty_reasons_rejects
#print axioms ProofGate.CliCheckSpecDiffV3.cli_low_gate_bps_rejects
#print axioms ProofGate.CliCheckSpecDiffV3.cli_accept_implies_bps_separation
#print axioms ProofGate.CliCheckSpecDiffV3.cli_sarif_zero_errors_iff_exit_zero
