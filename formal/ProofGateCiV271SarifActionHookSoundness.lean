-- SPDX-License-Identifier: MIT
/-!
# ProofGate v2.7.1 CI, SARIF v2.1.0 Strict Root & Action Hook Soundness
Package: SAAT-fsporkulubu9-202611300520
Work Item: IS-K4-PGLIVE-V271-CI-SARIF-ACTION-HOOK-20261130
Policy: Pure-Init Lean 4.36.0 (--trust=0 -DwarningAsError=true), zero sorryAx,
zero Classical.choice, zero ASCII-36 bytes (USD only).
-/
set_option autoImplicit false
set_option warningAsError true

namespace ProofGateCiV271

/-- 1. Input domain classification for the 6-ring Pure-AST CI-SARIF-Action gate. -/
inductive GateInput : Type where
  | boolVal : Bool -> GateInput
  | nonIntOrEvilSubclass : GateInput
  | intVal : Int -> GateInput

def inUnit100 (r : Int) : Bool :=
  decide (0 <= r) && decide (r <= 100)

def allInUnit100 (r0 r1 r2 r3 r4 r5 : Int) : Bool :=
  inUnit100 r0 && inUnit100 r1 && inUnit100 r2 && inUnit100 r3 && inUnit100 r4 && inUnit100 r5

def allAtLeast60 (r0 r1 r2 r3 r4 r5 : Int) : Bool :=
  decide (60 <= r0) && decide (60 <= r1) && decide (60 <= r2) &&
  decide (60 <= r3) && decide (60 <= r4) && decide (60 <= r5)

def certifiedScoreBps (r0 r1 r2 r3 r4 r5 : Int) : Int :=
  7200
    + 260 * ((r0 - 60) + (r1 - 60) + (r2 - 60) + (r3 - 60) + (r4 - 60) + (r5 - 60))
    + 2 * ((r0 - 60) * (r1 - 60) + (r1 - 60) * (r2 - 60) + (r2 - 60) * (r3 - 60)
           + (r3 - 60) * (r4 - 60) + (r4 - 60) * (r5 - 60) + (r5 - 60) * (r0 - 60))

def gateCoreBps (r0 r1 r2 r3 r4 r5 : Int) : Int :=
  if !(allInUnit100 r0 r1 r2 r3 r4 r5) then
    -32000
  else if !(allAtLeast60 r0 r1 r2 r3 r4 r5) then
    -29000
  else
    certifiedScoreBps r0 r1 r2 r3 r4 r5

def ciSarifActionGate6RingBps (g0 g1 g2 g3 g4 g5 : GateInput) : Int :=
  match g0, g1, g2, g3, g4, g5 with
  | GateInput.boolVal _, _, _, _, _, _ => -36000
  | _, GateInput.boolVal _, _, _, _, _ => -36000
  | _, _, GateInput.boolVal _, _, _, _ => -36000
  | _, _, _, GateInput.boolVal _, _, _ => -36000
  | _, _, _, _, GateInput.boolVal _, _ => -36000
  | _, _, _, _, _, GateInput.boolVal _ => -36000
  | GateInput.intVal r0, GateInput.intVal r1, GateInput.intVal r2,
    GateInput.intVal r3, GateInput.intVal r4, GateInput.intVal r5 =>
      gateCoreBps r0 r1 r2 r3 r4 r5
  | _, _, _, _, _, _ => -32000

private theorem gateCoreBps_eq_certified
    (r0 r1 r2 r3 r4 r5 : Int)
    (h0 : 60 <= r0 /\ r0 <= 100) (h1 : 60 <= r1 /\ r1 <= 100)
    (h2 : 60 <= r2 /\ r2 <= 100) (h3 : 60 <= r3 /\ r3 <= 100)
    (h4 : 60 <= r4 /\ r4 <= 100) (h5 : 60 <= r5 /\ r5 <= 100) :
    gateCoreBps r0 r1 r2 r3 r4 r5 = certifiedScoreBps r0 r1 r2 r3 r4 r5 := by
  have u0 : inUnit100 r0 = true := by
    unfold inUnit100
    rw [decide_eq_true (by omega : 0 <= r0), decide_eq_true h0.2]
    rfl
  have u1 : inUnit100 r1 = true := by
    unfold inUnit100
    rw [decide_eq_true (by omega : 0 <= r1), decide_eq_true h1.2]
    rfl
  have u2 : inUnit100 r2 = true := by
    unfold inUnit100
    rw [decide_eq_true (by omega : 0 <= r2), decide_eq_true h2.2]
    rfl
  have u3 : inUnit100 r3 = true := by
    unfold inUnit100
    rw [decide_eq_true (by omega : 0 <= r3), decide_eq_true h3.2]
    rfl
  have u4 : inUnit100 r4 = true := by
    unfold inUnit100
    rw [decide_eq_true (by omega : 0 <= r4), decide_eq_true h4.2]
    rfl
  have u5 : inUnit100 r5 = true := by
    unfold inUnit100
    rw [decide_eq_true (by omega : 0 <= r5), decide_eq_true h5.2]
    rfl
  have f_all : allAtLeast60 r0 r1 r2 r3 r4 r5 = true := by
    unfold allAtLeast60
    rw [decide_eq_true h0.1, decide_eq_true h1.1, decide_eq_true h2.1,
        decide_eq_true h3.1, decide_eq_true h4.1, decide_eq_true h5.1]
    rfl
  unfold gateCoreBps allInUnit100
  rw [u0, u1, u2, u3, u4, u5, f_all]
  rfl

structure TestModuleCounts where
  classCases : Nat
  bareDefTests : Nat
  failingBareTests : Nat

def unittestDiscovered (m : TestModuleCounts) : Nat := m.classCases

def pytestDiscovered (m : TestModuleCounts) : Nat := m.classCases + m.bareDefTests

def loaderBlindSpot (m : TestModuleCounts) : Nat := m.bareDefTests

def suiteUnittestTotal : List TestModuleCounts -> Nat
  | [] => 0
  | m :: ms => unittestDiscovered m + suiteUnittestTotal ms

def suitePytestTotal : List TestModuleCounts -> Nat
  | [] => 0
  | m :: ms => pytestDiscovered m + suitePytestTotal ms

def suiteBlindSpotTotal : List TestModuleCounts -> Nat
  | [] => 0
  | m :: ms => loaderBlindSpot m + suiteBlindSpotTotal ms

def wrapModuleForUnittest (m : TestModuleCounts) : TestModuleCounts :=
  { classCases := m.classCases + m.bareDefTests
    bareDefTests := 0
    failingBareTests := 0 }

def wrapSuiteForUnittest : List TestModuleCounts -> List TestModuleCounts
  | [] => []
  | m :: ms => wrapModuleForUnittest m :: wrapSuiteForUnittest ms

def moduleDiscoverClean (m : TestModuleCounts) : Bool :=
  decide (1 <= m.classCases) && decide (m.bareDefTests = 0)

structure SarifRootDoc where
  hasDollarSchemaKey : Bool
  hasNonStandardRootKey : Bool
  hasVersion210 : Bool
  hasRunsArray : Bool
  hasPropertyBagSchemaUri : Bool
  bodyChr36Count : Nat

def sarifTotalChr36 (d : SarifRootDoc) : Nat :=
  (if d.hasDollarSchemaKey then 1 else 0) + d.bodyChr36Count

def kural3CompliantSarif (d : SarifRootDoc) : Bool :=
  decide (sarifTotalChr36 d = 0)

def oasisCodeScanningValidSarif (d : SarifRootDoc) : Bool :=
  (!d.hasNonStandardRootKey) && d.hasVersion210 && d.hasRunsArray

def dualCompliantSarif (d : SarifRootDoc) : Bool :=
  kural3CompliantSarif d && oasisCodeScanningValidSarif d

structure FundingManifest where
  hasOptionalDollarSchema : Bool
  hasVersionV110 : Bool
  hasEntity : Bool
  hasProjects : Bool
  hasFunding : Bool
  payloadChr36 : Nat

def fundingManifestChr36 (f : FundingManifest) : Nat :=
  (if f.hasOptionalDollarSchema then 1 else 0) + f.payloadChr36

def fundingV110SchemaValid (f : FundingManifest) : Bool :=
  f.hasVersionV110 && f.hasEntity && f.hasProjects && f.hasFunding

def projectOptionalSchemaOut (f : FundingManifest) : FundingManifest :=
  { f with hasOptionalDollarSchema := false }

structure CiFiveJobState where
  py310Ok : Bool
  py311Ok : Bool
  py312Ok : Bool
  v271SarifActionOk : Bool
  leanKernelReplayOk : Bool
  repoChr36Count : Nat
  hostPathLeakCount : Nat

def ciWorkflowGreen (s : CiFiveJobState) : Bool :=
  s.py310Ok && s.py311Ok && s.py312Ok && s.v271SarifActionOk && s.leanKernelReplayOk &&
  decide (s.repoChr36Count = 0) && decide (s.hostPathLeakCount = 0)

theorem thm01_bool_sentinel_rejected (b : Bool) (g1 g2 g3 g4 g5 : GateInput) :
    ciSarifActionGate6RingBps (GateInput.boolVal b) g1 g2 g3 g4 g5 = -36000 := by
  cases b <;> rfl
#print axioms thm01_bool_sentinel_rejected

theorem thm02_evilint_subclass_rejected :
    ciSarifActionGate6RingBps
      GateInput.nonIntOrEvilSubclass
      (GateInput.intVal 100) (GateInput.intVal 100)
      (GateInput.intVal 100) (GateInput.intVal 100) (GateInput.intVal 100) = -32000 := by
  rfl
#print axioms thm02_evilint_subclass_rejected

theorem thm03_ood_negative_and_above100_rejected :
    gateCoreBps (-1) 90 90 90 90 90 = -32000 /\
    gateCoreBps 90 90 90 90 90 101 = -32000 := by
  decide
#print axioms thm03_ood_negative_and_above100_rejected

theorem thm04_floor_59_veto_and_60_anchor :
    gateCoreBps 59 100 100 100 100 100 = -29000 /\
    gateCoreBps 60 60 60 60 60 60 = 7200 := by
  decide
#print axioms thm04_floor_59_veto_and_60_anchor

theorem thm05_separation_cliff_36200_bps :
    gateCoreBps 60 60 60 60 60 60 - gateCoreBps 59 60 60 60 60 60 = 36200 := by
  decide
#print axioms thm05_separation_cliff_36200_bps

theorem thm06_lock80_and_max100_anchors :
    gateCoreBps 80 80 80 80 80 80 = 43200 /\
    gateCoreBps 100 100 100 100 100 100 = 88800 := by
  decide
#print axioms thm06_lock80_and_max100_anchors

theorem thm07_live_v271_ci_witness_87544_bps :
    gateCoreBps 100 100 100 98 99 100 = 87544 := by
  decide
#print axioms thm07_live_v271_ci_witness_87544_bps

theorem thm08_certified_pass_lower_bound
    (r0 r1 r2 r3 r4 r5 : Int)
    (h0 : 60 <= r0 /\ r0 <= 100) (h1 : 60 <= r1 /\ r1 <= 100)
    (h2 : 60 <= r2 /\ r2 <= 100) (h3 : 60 <= r3 /\ r3 <= 100)
    (h4 : 60 <= r4 /\ r4 <= 100) (h5 : 60 <= r5 /\ r5 <= 100) :
    7200 <= gateCoreBps r0 r1 r2 r3 r4 r5 := by
  rw [gateCoreBps_eq_certified r0 r1 r2 r3 r4 r5 h0 h1 h2 h3 h4 h5]
  unfold certifiedScoreBps
  have p01 : 0 <= (r0 - 60) * (r1 - 60) := Int.mul_nonneg (by omega) (by omega)
  have p12 : 0 <= (r1 - 60) * (r2 - 60) := Int.mul_nonneg (by omega) (by omega)
  have p23 : 0 <= (r2 - 60) * (r3 - 60) := Int.mul_nonneg (by omega) (by omega)
  have p34 : 0 <= (r3 - 60) * (r4 - 60) := Int.mul_nonneg (by omega) (by omega)
  have p45 : 0 <= (r4 - 60) * (r5 - 60) := Int.mul_nonneg (by omega) (by omega)
  have p50 : 0 <= (r5 - 60) * (r0 - 60) := Int.mul_nonneg (by omega) (by omega)
  omega
#print axioms thm08_certified_pass_lower_bound

theorem thm09_strict_unit_step_r0_ge_260
    (r0 r1 r2 r3 r4 r5 : Int)
    (h0 : 60 <= r0 /\ r0 <= 99) (h1 : 60 <= r1 /\ r1 <= 100)
    (h2 : 60 <= r2 /\ r2 <= 100) (h3 : 60 <= r3 /\ r3 <= 100)
    (h4 : 60 <= r4 /\ r4 <= 100) (h5 : 60 <= r5 /\ r5 <= 100) :
    gateCoreBps (r0 + 1) r1 r2 r3 r4 r5 - gateCoreBps r0 r1 r2 r3 r4 r5 >= 260 := by
  have h0_up : 60 <= r0 + 1 /\ r0 + 1 <= 100 := by omega
  have h0_lo : 60 <= r0 /\ r0 <= 100 := by omega
  rw [gateCoreBps_eq_certified (r0 + 1) r1 r2 r3 r4 r5 h0_up h1 h2 h3 h4 h5,
      gateCoreBps_eq_certified r0 r1 r2 r3 r4 r5 h0_lo h1 h2 h3 h4 h5]
  unfold certifiedScoreBps
  have s0 : r0 + 1 - 60 = (r0 - 60) + 1 := by omega
  have e1 : (r0 + 1 - 60) * (r1 - 60) = (r0 - 60) * (r1 - 60) + (r1 - 60) := by
    rw [s0, Int.add_mul, Int.one_mul]
  have e2 : (r5 - 60) * (r0 + 1 - 60) = (r5 - 60) * (r0 - 60) + (r5 - 60) := by
    rw [s0, Int.mul_add, Int.mul_one]
  rw [e1, e2]
  omega
#print axioms thm09_strict_unit_step_r0_ge_260

theorem thm10_cyclic_hessian_edge01_plus2
    (r0 r1 r2 r3 r4 r5 : Int)
    (h0 : 60 <= r0 /\ r0 <= 99) (h1 : 60 <= r1 /\ r1 <= 99)
    (h2 : 60 <= r2 /\ r2 <= 100) (h3 : 60 <= r3 /\ r3 <= 100)
    (h4 : 60 <= r4 /\ r4 <= 100) (h5 : 60 <= r5 /\ r5 <= 100) :
    gateCoreBps (r0 + 1) (r1 + 1) r2 r3 r4 r5
      - gateCoreBps (r0 + 1) r1 r2 r3 r4 r5
      - gateCoreBps r0 (r1 + 1) r2 r3 r4 r5
      + gateCoreBps r0 r1 r2 r3 r4 r5 = 2 := by
  have h0u : 60 <= r0 + 1 /\ r0 + 1 <= 100 := by omega
  have h0l : 60 <= r0 /\ r0 <= 100 := by omega
  have h1u : 60 <= r1 + 1 /\ r1 + 1 <= 100 := by omega
  have h1l : 60 <= r1 /\ r1 <= 100 := by omega
  rw [gateCoreBps_eq_certified (r0 + 1) (r1 + 1) r2 r3 r4 r5 h0u h1u h2 h3 h4 h5,
      gateCoreBps_eq_certified (r0 + 1) r1 r2 r3 r4 r5 h0u h1l h2 h3 h4 h5,
      gateCoreBps_eq_certified r0 (r1 + 1) r2 r3 r4 r5 h0l h1u h2 h3 h4 h5,
      gateCoreBps_eq_certified r0 r1 r2 r3 r4 r5 h0l h1l h2 h3 h4 h5]
  unfold certifiedScoreBps
  have s0 : r0 + 1 - 60 = (r0 - 60) + 1 := by omega
  have s1 : r1 + 1 - 60 = (r1 - 60) + 1 := by omega
  have p11 : (r0 + 1 - 60) * (r1 + 1 - 60) = (r0 - 60) * (r1 - 60) + (r0 - 60) + (r1 - 60) + 1 := by
    rw [s0, s1, Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_one]
    omega
  have p10 : (r0 + 1 - 60) * (r1 - 60) = (r0 - 60) * (r1 - 60) + (r1 - 60) := by
    rw [s0, Int.add_mul, Int.one_mul]
  have p01 : (r0 - 60) * (r1 + 1 - 60) = (r0 - 60) * (r1 - 60) + (r0 - 60) := by
    rw [s1, Int.mul_add, Int.mul_one]
  have q12 : (r1 + 1 - 60) * (r2 - 60) = (r1 - 60) * (r2 - 60) + (r2 - 60) := by
    rw [s1, Int.add_mul, Int.one_mul]
  have q50 : (r5 - 60) * (r0 + 1 - 60) = (r5 - 60) * (r0 - 60) + (r5 - 60) := by
    rw [s0, Int.mul_add, Int.mul_one]
  rw [p11, p10, p01, q12, q50]
  omega
#print axioms thm10_cyclic_hessian_edge01_plus2

theorem thm11_cyclic_hessian_wrap50_plus2
    (r0 r1 r2 r3 r4 r5 : Int)
    (h0 : 60 <= r0 /\ r0 <= 99) (h1 : 60 <= r1 /\ r1 <= 100)
    (h2 : 60 <= r2 /\ r2 <= 100) (h3 : 60 <= r3 /\ r3 <= 100)
    (h4 : 60 <= r4 /\ r4 <= 100) (h5 : 60 <= r5 /\ r5 <= 99) :
    gateCoreBps (r0 + 1) r1 r2 r3 r4 (r5 + 1)
      - gateCoreBps (r0 + 1) r1 r2 r3 r4 r5
      - gateCoreBps r0 r1 r2 r3 r4 (r5 + 1)
      + gateCoreBps r0 r1 r2 r3 r4 r5 = 2 := by
  have h0u : 60 <= r0 + 1 /\ r0 + 1 <= 100 := by omega
  have h0l : 60 <= r0 /\ r0 <= 100 := by omega
  have h5u : 60 <= r5 + 1 /\ r5 + 1 <= 100 := by omega
  have h5l : 60 <= r5 /\ r5 <= 100 := by omega
  rw [gateCoreBps_eq_certified (r0 + 1) r1 r2 r3 r4 (r5 + 1) h0u h1 h2 h3 h4 h5u,
      gateCoreBps_eq_certified (r0 + 1) r1 r2 r3 r4 r5 h0u h1 h2 h3 h4 h5l,
      gateCoreBps_eq_certified r0 r1 r2 r3 r4 (r5 + 1) h0l h1 h2 h3 h4 h5u,
      gateCoreBps_eq_certified r0 r1 r2 r3 r4 r5 h0l h1 h2 h3 h4 h5l]
  unfold certifiedScoreBps
  have s0 : r0 + 1 - 60 = (r0 - 60) + 1 := by omega
  have s5 : r5 + 1 - 60 = (r5 - 60) + 1 := by omega
  have w11 : (r5 + 1 - 60) * (r0 + 1 - 60) = (r5 - 60) * (r0 - 60) + (r5 - 60) + (r0 - 60) + 1 := by
    rw [s5, s0, Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_one]
    omega
  have w01 : (r5 - 60) * (r0 + 1 - 60) = (r5 - 60) * (r0 - 60) + (r5 - 60) := by
    rw [s0, Int.mul_add, Int.mul_one]
  have w10 : (r5 + 1 - 60) * (r0 - 60) = (r5 - 60) * (r0 - 60) + (r0 - 60) := by
    rw [s5, Int.add_mul, Int.one_mul]
  have q01 : (r0 + 1 - 60) * (r1 - 60) = (r0 - 60) * (r1 - 60) + (r1 - 60) := by
    rw [s0, Int.add_mul, Int.one_mul]
  have q45 : (r4 - 60) * (r5 + 1 - 60) = (r4 - 60) * (r5 - 60) + (r4 - 60) := by
    rw [s5, Int.mul_add, Int.mul_one]
  rw [w11, w01, w10, q01, q45]
  omega
#print axioms thm11_cyclic_hessian_wrap50_plus2

theorem thm12_suite_pytest_eq_unittest_plus_blindspot (ms : List TestModuleCounts) :
    suitePytestTotal ms = suiteUnittestTotal ms + suiteBlindSpotTotal ms := by
  induction ms with
  | nil => rfl
  | cons m rest ih =>
      simp only [suitePytestTotal, suiteUnittestTotal, suiteBlindSpotTotal,
                 pytestDiscovered, unittestDiscovered, loaderBlindSpot]
      omega
#print axioms thm12_suite_pytest_eq_unittest_plus_blindspot

theorem thm13_origin_main_8c6fe4a_28_skipped_tests_witness :
    let baseSuite : List TestModuleCounts :=
      [ { classCases := 311, bareDefTests := 0, failingBareTests := 0 }
      , { classCases := 0, bareDefTests := 12, failingBareTests := 1 }
      , { classCases := 0, bareDefTests := 16, failingBareTests := 1 } ]
    suiteUnittestTotal baseSuite = 311 /\
    suitePytestTotal baseSuite = 339 /\
    suiteBlindSpotTotal baseSuite = 28 := by
  decide
#print axioms thm13_origin_main_8c6fe4a_28_skipped_tests_witness

theorem thm14_wrapped_suite_eliminates_all_blindspots (ms : List TestModuleCounts) :
    suiteBlindSpotTotal (wrapSuiteForUnittest ms) = 0 := by
  induction ms with
  | nil => rfl
  | cons m rest ih =>
      simp only [wrapSuiteForUnittest, suiteBlindSpotTotal, wrapModuleForUnittest, loaderBlindSpot]
      omega
#print axioms thm14_wrapped_suite_eliminates_all_blindspots

theorem thm15_wrapped_suite_restores_exact_loader_parity (ms : List TestModuleCounts) :
    suiteUnittestTotal (wrapSuiteForUnittest ms) = suitePytestTotal ms := by
  induction ms with
  | nil => rfl
  | cons m rest ih =>
      simp only [wrapSuiteForUnittest, suiteUnittestTotal, suitePytestTotal,
                 wrapModuleForUnittest, unittestDiscovered, pytestDiscovered]
      omega
#print axioms thm15_wrapped_suite_restores_exact_loader_parity

theorem thm16_discover_clean_implies_positive_and_zero_blindspot
    (m : TestModuleCounts) (h : moduleDiscoverClean m = true) :
    1 <= m.classCases /\ loaderBlindSpot m = 0 := by
  unfold moduleDiscoverClean loaderBlindSpot at *
  revert h
  cases h1 : decide (1 <= m.classCases) <;> cases h2 : decide (m.bareDefTests = 0) <;> simp
  exact ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
#print axioms thm16_discover_clean_implies_positive_and_zero_blindspot

theorem thm17_v271_expanded_suite_362_cases_zero_blindspots :
    let v271Suite : List TestModuleCounts :=
      [ { classCases := 311, bareDefTests := 0, failingBareTests := 0 }
      , { classCases := 12, bareDefTests := 0, failingBareTests := 0 }
      , { classCases := 16, bareDefTests := 0, failingBareTests := 0 }
      , { classCases := 11, bareDefTests := 0, failingBareTests := 0 }
      , { classCases := 12, bareDefTests := 0, failingBareTests := 0 } ]
    suiteUnittestTotal v271Suite = 362 /\
    suiteBlindSpotTotal v271Suite = 0 := by
  decide
#print axioms thm17_v271_expanded_suite_362_cases_zero_blindspots

theorem thm18_dollar_schema_sarif_violates_kural3 (b : Bool) (n : Nat) :
    kural3CompliantSarif
      { hasDollarSchemaKey := true
        hasNonStandardRootKey := false
        hasVersion210 := true
        hasRunsArray := true
        hasPropertyBagSchemaUri := b
        bodyChr36Count := n } = false := by
  unfold kural3CompliantSarif sarifTotalChr36
  simp
#print axioms thm18_dollar_schema_sarif_violates_kural3

theorem thm19_nonstandard_root_sarif_violates_oasis_codescanning :
    oasisCodeScanningValidSarif
      { hasDollarSchemaKey := false
        hasNonStandardRootKey := true
        hasVersion210 := true
        hasRunsArray := true
        hasPropertyBagSchemaUri := false
        bodyChr36Count := 0 } = false := by
  rfl
#print axioms thm19_nonstandard_root_sarif_violates_oasis_codescanning

theorem thm20_propertybag_sarif_satisfies_both_kural3_and_oasis :
    dualCompliantSarif
      { hasDollarSchemaKey := false
        hasNonStandardRootKey := false
        hasVersion210 := true
        hasRunsArray := true
        hasPropertyBagSchemaUri := true
        bodyChr36Count := 0 } = true := by
  rfl
#print axioms thm20_propertybag_sarif_satisfies_both_kural3_and_oasis

theorem thm21_funding_optional_schema_projection_preserves_validity_and_zeros_chr36
    (f : FundingManifest)
    (hv : fundingV110SchemaValid f = true)
    (hp : f.payloadChr36 = 0) :
    fundingV110SchemaValid (projectOptionalSchemaOut f) = true /\
    fundingManifestChr36 (projectOptionalSchemaOut f) = 0 := by
  unfold projectOptionalSchemaOut fundingV110SchemaValid fundingManifestChr36 at *
  simp [hv, hp]
#print axioms thm21_funding_optional_schema_projection_preserves_validity_and_zeros_chr36

theorem thm22_run_46356559387_failure_witness_blocked :
    ciWorkflowGreen
      { py310Ok := false
        py311Ok := false
        py312Ok := false
        v271SarifActionOk := false
        leanKernelReplayOk := false
        repoChr36Count := 1
        hostPathLeakCount := 1 } = false := by
  rfl
#print axioms thm22_run_46356559387_failure_witness_blocked

theorem thm23_ci_workflow_green_soundness
    (s : CiFiveJobState)
    (hg : ciWorkflowGreen s = true) :
    s.py310Ok = true /\ s.py311Ok = true /\ s.py312Ok = true /\
    s.v271SarifActionOk = true /\ s.leanKernelReplayOk = true /\
    s.repoChr36Count = 0 /\ s.hostPathLeakCount = 0 := by
  unfold ciWorkflowGreen at hg
  rcases s with ⟨j1, j2, j3, j4, j5, c36, hleak⟩
  cases j1 <;> cases j2 <;> cases j3 <;> cases j4 <;> cases j5 <;> simp at hg
  exact ⟨rfl, rfl, rfl, rfl, rfl, hg.1, hg.2⟩
#print axioms thm23_ci_workflow_green_soundness

theorem thm24_v271_repaired_state_green_certificate :
    ciWorkflowGreen
      { py310Ok := true
        py311Ok := true
        py312Ok := true
        v271SarifActionOk := true
        leanKernelReplayOk := true
        repoChr36Count := 0
        hostPathLeakCount := 0 } = true := by
  rfl
#print axioms thm24_v271_repaired_state_green_certificate

end ProofGateCiV271
