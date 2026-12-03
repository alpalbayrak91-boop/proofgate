-- SPDX-FileCopyrightText: 2026 AlpLab Research
-- SPDX-License-Identifier: MIT
/-!
Pure-Init Lean 4.36.0 Soundness Specification for
SpecDiffRewardHackGate v4.0.0 + Hardened CLI Fail-Closed Boundary.
-/
set_option autoImplicit false

namespace ProofGate.SpecDiffV4Cli

structure CliInputState where
  flagSelfTest : Bool
  flagAdvDemo : Bool
  hasBasePath : Bool
  hasHeadPath : Bool
  bothRegularFiles : Bool
  isSelfAlias : Bool
  withinSizeCap : Bool
  ioReadOk : Bool
  baselineNonEmpty : Bool
  v4SignalsClean : Bool
  gateBps : Int
  chr36Clean : Bool
  deriving DecidableEq, Repr

def conflictingFlags (s : CliInputState) : Bool :=
  (s.flagSelfTest && s.flagAdvDemo) ||
  ((s.flagSelfTest || s.flagAdvDemo) && (s.hasBasePath || s.hasHeadPath))

def cliAcceptV4 (s : CliInputState) : Bool :=
  if conflictingFlags s then false
  else if s.flagAdvDemo then false
  else if s.flagSelfTest then
    s.v4SignalsClean && decide (5400 ≤ s.gateBps) && s.chr36Clean
  else
    s.hasBasePath && s.hasHeadPath && s.bothRegularFiles &&
    (!s.isSelfAlias) && s.withinSizeCap && s.ioReadOk &&
    s.baselineNonEmpty && s.v4SignalsClean &&
    decide (5400 ≤ s.gateBps) && s.chr36Clean

def cliExitCodeV4 (s : CliInputState) : Nat :=
  if cliAcceptV4 s then 0 else 1

theorem cli_accept_v4_iff_exit_zero (s : CliInputState) :
    cliExitCodeV4 s = 0 ↔ cliAcceptV4 s = true := by
  unfold cliExitCodeV4
  cases h : cliAcceptV4 s <;> simp

theorem no_args_without_selftest_fails_closed (s : CliInputState)
    (hst : s.flagSelfTest = false) (hadv : s.flagAdvDemo = false)
    (hb : s.hasBasePath = false) (hh : s.hasHeadPath = false) :
    cliExitCodeV4 s = 1 := by
  unfold cliExitCodeV4 cliAcceptV4 conflictingFlags
  simp [hst, hadv, hb, hh]

theorem selftest_with_files_fails_closed (s : CliInputState)
    (hst : s.flagSelfTest = true) (hb : s.hasBasePath = true) :
    cliExitCodeV4 s = 1 := by
  unfold cliExitCodeV4 cliAcceptV4 conflictingFlags
  simp [hst, hb]

theorem both_flags_conflict_fails_closed (s : CliInputState)
    (hst : s.flagSelfTest = true) (hadv : s.flagAdvDemo = true) :
    cliExitCodeV4 s = 1 := by
  unfold cliExitCodeV4 cliAcceptV4 conflictingFlags
  simp [hst, hadv]

theorem self_alias_always_fails_closed (s : CliInputState)
    (hst : s.flagSelfTest = false) (hadv : s.flagAdvDemo = false)
    (halias : s.isSelfAlias = true) :
    cliExitCodeV4 s = 1 := by
  unfold cliExitCodeV4 cliAcceptV4 conflictingFlags
  simp [hst, hadv, halias]

theorem non_regular_file_always_fails_closed (s : CliInputState)
    (hst : s.flagSelfTest = false) (hadv : s.flagAdvDemo = false)
    (hreg : s.bothRegularFiles = false) :
    cliExitCodeV4 s = 1 := by
  unfold cliExitCodeV4 cliAcceptV4 conflictingFlags
  simp [hst, hadv, hreg]

theorem oversize_file_always_fails_closed (s : CliInputState)
    (hst : s.flagSelfTest = false) (hadv : s.flagAdvDemo = false)
    (hcap : s.withinSizeCap = false) :
    cliExitCodeV4 s = 1 := by
  unfold cliExitCodeV4 cliAcceptV4 conflictingFlags
  simp [hst, hadv, hcap]

theorem empty_baseline_always_fails_closed (s : CliInputState)
    (hst : s.flagSelfTest = false) (hadv : s.flagAdvDemo = false)
    (hempty : s.baselineNonEmpty = false) :
    cliExitCodeV4 s = 1 := by
  unfold cliExitCodeV4 cliAcceptV4 conflictingFlags
  simp [hst, hadv, hempty]

theorem chr36_leak_always_fails_closed (s : CliInputState)
    (hchr : s.chr36Clean = false) :
    cliExitCodeV4 s = 1 := by
  unfold cliExitCodeV4 cliAcceptV4
  cases hc : conflictingFlags s <;> cases ha : s.flagAdvDemo <;> cases hs : s.flagSelfTest <;> simp [hchr]

end ProofGate.SpecDiffV4Cli

#print axioms ProofGate.SpecDiffV4Cli.cli_accept_v4_iff_exit_zero
#print axioms ProofGate.SpecDiffV4Cli.no_args_without_selftest_fails_closed
#print axioms ProofGate.SpecDiffV4Cli.selftest_with_files_fails_closed
#print axioms ProofGate.SpecDiffV4Cli.both_flags_conflict_fails_closed
#print axioms ProofGate.SpecDiffV4Cli.self_alias_always_fails_closed
#print axioms ProofGate.SpecDiffV4Cli.non_regular_file_always_fails_closed
#print axioms ProofGate.SpecDiffV4Cli.oversize_file_always_fails_closed
#print axioms ProofGate.SpecDiffV4Cli.empty_baseline_always_fails_closed
#print axioms ProofGate.SpecDiffV4Cli.chr36_leak_always_fails_closed
