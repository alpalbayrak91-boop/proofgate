/-
SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
SPDX-License-Identifier: MIT

Module: ProofGatePytestUnittestParitySoundness.lean
Package: EYLEM-623-MAIN-PYTEST-HEAL-20261130 (KONU-4-ONCU-ARGE-VITRIN)
Toolchain: Lean 4.36.0 Pure-Init (--trust=0 -DwarningAsError=true, leanchecker)
Policy: Zero sorryAx, zero Classical.choice, zero ASCII-36 bytes (USD only).

Formalizes the differential counterexamples and universal soundness properties for:
  - PG-PARITY-D1: Orphaned top-level def test_* blindspot when unittestCases >= topLevelDefs
    (concrete witness from tests/test_spec_diff_reward_hack_gate.py: 7 >= 2 with 2 orphans).
  - PG-PARITY-D2: AST call-graph orphan, unbridged pytest fixture arity, and unguarded
    pytest import/decorator rejection in audit_unittest_discover_parity v2.
  - PG-CI-PYTEST-GATE (D3): Dual-runner (unittest && pytest) CI conjunction vs unittest-only.
  - PG-TEST-LEAN-VACUITY (D4): Fail-closed PROOFGATE_REQUIRE_LEAN_TESTS=1 toolchain gate.
-/
set_option autoImplicit false
set_option warningAsError true

namespace ProofGatePytestUnittestParitySoundness

/-- Pure-AST module summary extracted by audit_unittest_discover_parity. -/
structure ModuleParitySummary where
  unittestCases : Nat
  topLevelDefs : Nat
  orphanTopDefs : Nat
  unbridgedFixtures : Nat
  unguardedPytestImports : Nat
  unguardedPytestDecorators : Nat

/-- Constructive boolean equality on Nat without Classical.choice. -/
def natIsZero (n : Nat) : Bool :=
  match n with
  | 0 => true
  | _ + 1 => false

/-- Constructive (a <= b) on Nat without Classical.choice. -/
def natLeBool : Nat -> Nat -> Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natLeBool a b

/-- Legacy v2.7.1 cardinality-only parity gate (blind to orphans when unittestCases >= topLevelDefs). -/
def legacyParityGate (m : ModuleParitySummary) : Bool :=
  natIsZero m.unguardedPytestImports
  && natLeBool 1 m.unittestCases
  && natLeBool m.topLevelDefs m.unittestCases

/-- Hardened v2.7.2 AST call-graph, fixture-arity, and decorator parity gate. -/
def hardenedParityGateV2 (m : ModuleParitySummary) : Bool :=
  natIsZero m.unguardedPytestImports
  && natIsZero m.unguardedPytestDecorators
  && natLeBool 1 m.unittestCases
  && natLeBool m.topLevelDefs m.unittestCases
  && natIsZero m.orphanTopDefs
  && natIsZero m.unbridgedFixtures

/-- Fixture call-arity satisfaction predicate for top-level def test_*(arg1, ...). -/
def fixtureSatisfied (reqArity providedArity : Nat) (bridgedByHelper : Bool) : Bool :=
  bridgedByHelper || natLeBool reqArity providedArity

/-- Repository-wide module list parity gate. -/
def repoParityGateV2 : List ModuleParitySummary -> Bool
  | [] => true
  | m :: ms => hardenedParityGateV2 m && repoParityGateV2 ms

/-- Constructive structural equality on ModuleParitySummary. -/
def eqNatBool : Nat -> Nat -> Bool
  | 0, 0 => true
  | a + 1, b + 1 => eqNatBool a b
  | _, _ => false

def eqSummary (a b : ModuleParitySummary) : Bool :=
  eqNatBool a.unittestCases b.unittestCases
  && eqNatBool a.topLevelDefs b.topLevelDefs
  && eqNatBool a.orphanTopDefs b.orphanTopDefs
  && eqNatBool a.unbridgedFixtures b.unbridgedFixtures
  && eqNatBool a.unguardedPytestImports b.unguardedPytestImports
  && eqNatBool a.unguardedPytestDecorators b.unguardedPytestDecorators

/-- Constructive membership check on List ModuleParitySummary. -/
def memSummary (target : ModuleParitySummary) : List ModuleParitySummary -> Bool
  | [] => false
  | m :: ms => eqSummary target m || memSummary target ms

/-- Legacy D4 Lean test gate: only runs when reqLean && hasToolchain, returning vacuous true when missing. -/
def legacyLeanTestGate (reqLean hasToolchain replayOk : Bool) : Bool :=
  if reqLean && hasToolchain then replayOk else true

/-- Hardened D4 Lean test gate: fails closed if reqLean && !hasToolchain, and replays whenever hasToolchain. -/
def hardenedLeanTestGate (reqLean hasToolchain replayOk : Bool) : Bool :=
  match hasToolchain with
  | false => !reqLean
  | true => replayOk

/-- Dual-runner CI gate requiring both stdlib unittest discover and pytest to pass. -/
def dualRunnerCiGate (unittestOk pytestOk : Bool) : Bool :=
  unittestOk && pytestOk

/-- Concrete witness from tests/test_spec_diff_reward_hack_gate.py before D1 fix: 7 TestCase methods, 2 orphaned top-level tests. -/
def specDiffOrphanWitness : ModuleParitySummary :=
  { unittestCases := 7
  , topLevelDefs := 2
  , orphanTopDefs := 2
  , unbridgedFixtures := 0
  , unguardedPytestImports := 0
  , unguardedPytestDecorators := 0 }

def unbridgedFixtureWitness : ModuleParitySummary :=
  { unittestCases := 5
  , topLevelDefs := 3
  , orphanTopDefs := 0
  , unbridgedFixtures := 1
  , unguardedPytestImports := 0
  , unguardedPytestDecorators := 0 }

def unguardedDecoratorWitness : ModuleParitySummary :=
  { unittestCases := 4
  , topLevelDefs := 0
  , orphanTopDefs := 0
  , unbridgedFixtures := 0
  , unguardedPytestImports := 0
  , unguardedPytestDecorators := 1 }

/-- Theorem 01 (Concrete witness via rfl): Legacy cardinality gate falsely accepts the 7-vs-2 orphan module. -/
theorem thm01_d1_spec_diff_orphan_witness_legacy_blind :
    legacyParityGate specDiffOrphanWitness = true := rfl
#print axioms thm01_d1_spec_diff_orphan_witness_legacy_blind

/-- Theorem 02 (Concrete witness via rfl): Hardened v2 gate rejects the 7-vs-2 orphan module. -/
theorem thm02_d1_spec_diff_orphan_witness_v2_blocks :
    hardenedParityGateV2 specDiffOrphanWitness = false := rfl
#print axioms thm02_d1_spec_diff_orphan_witness_v2_blocks

/-- Theorem 03 (Concrete witness via rfl): Unbridged pytest fixture call passes legacy gate but fails v2 gate. -/
theorem thm03_d2_unbridged_fixture_witness_differential :
    legacyParityGate unbridgedFixtureWitness = true
    ∧ hardenedParityGateV2 unbridgedFixtureWitness = false := ⟨rfl, rfl⟩
#print axioms thm03_d2_unbridged_fixture_witness_differential

/-- Theorem 04 (Concrete witness via rfl): Unguarded @pytest.mark decorator passes legacy gate but fails v2 gate. -/
theorem thm04_d2_unguarded_decorator_witness_differential :
    legacyParityGate unguardedDecoratorWitness = true
    ∧ hardenedParityGateV2 unguardedDecoratorWitness = false := ⟨rfl, rfl⟩
#print axioms thm04_d2_unguarded_decorator_witness_differential

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | false => cases h
  | true => rfl

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | false => cases h
  | true => exact h

private theorem natIsZero_eq_true_imp (n : Nat) (h : natIsZero n = true) : n = 0 := by
  cases n with
  | zero => rfl
  | succ _ => cases h

private theorem natLeBool_sound : ∀ a b : Nat, natLeBool a b = true -> a ≤ b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => Nat.succ_le_succ (natLeBool_sound a b h)

private theorem natLeBool_complete : ∀ a b : Nat, a ≤ b -> natLeBool a b = true
  | 0, _, _ => rfl
  | a + 1, 0, h => nomatch (Nat.not_succ_le_zero a h)
  | a + 1, b + 1, h => natLeBool_complete a b (Nat.le_of_succ_le_succ h)

private theorem eqNatBool_sound : ∀ a b : Nat, eqNatBool a b = true -> a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => nomatch h
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => congrArg Nat.succ (eqNatBool_sound a b h)

/-- Theorem 05 (Universal): Hardened v2 parity gate strictly refines legacy parity gate for all summaries. -/
theorem thm05_v2_strictly_refines_legacy (m : ModuleParitySummary)
    (h : hardenedParityGateV2 m = true) :
    legacyParityGate m = true := by
  unfold hardenedParityGateV2 at h
  have h5 := bool_and_left h
  have h4 := bool_and_left h5
  have h3 := bool_and_left h4
  have h2 := bool_and_left h3
  have hImp := bool_and_left h2
  have hPos := bool_and_right h3
  have hCard := bool_and_right h4
  unfold legacyParityGate
  rw [hImp, hPos, hCard]
  rfl
#print axioms thm05_v2_strictly_refines_legacy

/-- Theorem 06 (Universal): Hardened v2 acceptance guarantees at least one discoverable unittest case. -/
theorem thm06_v2_accept_implies_pos_unittest_cases (m : ModuleParitySummary)
    (h : hardenedParityGateV2 m = true) :
    1 ≤ m.unittestCases := by
  unfold hardenedParityGateV2 at h
  have h3 := bool_and_left (bool_and_left (bool_and_left h))
  exact natLeBool_sound 1 m.unittestCases (bool_and_right h3)
#print axioms thm06_v2_accept_implies_pos_unittest_cases

/-- Theorem 07 (Universal): Hardened v2 acceptance guarantees zero orphaned top-level test functions. -/
theorem thm07_v2_accept_implies_zero_orphans (m : ModuleParitySummary)
    (h : hardenedParityGateV2 m = true) :
    m.orphanTopDefs = 0 := by
  unfold hardenedParityGateV2 at h
  have h5 := bool_and_left h
  exact natIsZero_eq_true_imp m.orphanTopDefs (bool_and_right h5)
#print axioms thm07_v2_accept_implies_zero_orphans

/-- Theorem 08 (Universal): Hardened v2 acceptance guarantees zero unbridged pytest fixture calls. -/
theorem thm08_v2_accept_implies_zero_unbridged_fixtures (m : ModuleParitySummary)
    (h : hardenedParityGateV2 m = true) :
    m.unbridgedFixtures = 0 := by
  unfold hardenedParityGateV2 at h
  exact natIsZero_eq_true_imp m.unbridgedFixtures (bool_and_right h)
#print axioms thm08_v2_accept_implies_zero_unbridged_fixtures

/-- Theorem 09 (Universal): Hardened v2 acceptance guarantees zero unguarded pytest imports anywhere in AST. -/
theorem thm09_v2_accept_implies_zero_unguarded_imports (m : ModuleParitySummary)
    (h : hardenedParityGateV2 m = true) :
    m.unguardedPytestImports = 0 := by
  unfold hardenedParityGateV2 at h
  have h2 := bool_and_left (bool_and_left (bool_and_left (bool_and_left h)))
  exact natIsZero_eq_true_imp m.unguardedPytestImports (bool_and_left h2)
#print axioms thm09_v2_accept_implies_zero_unguarded_imports

/-- Theorem 10 (Universal): Hardened v2 acceptance guarantees zero unguarded pytest decorators. -/
theorem thm10_v2_accept_implies_zero_unguarded_decorators (m : ModuleParitySummary)
    (h : hardenedParityGateV2 m = true) :
    m.unguardedPytestDecorators = 0 := by
  unfold hardenedParityGateV2 at h
  have h2 := bool_and_left (bool_and_left (bool_and_left (bool_and_left h)))
  exact natIsZero_eq_true_imp m.unguardedPytestDecorators (bool_and_right h2)
#print axioms thm10_v2_accept_implies_zero_unguarded_decorators

/-- Theorem 11 (Universal): Fixture satisfaction requires either helper bridging or sufficient call arity. -/
theorem thm11_fixture_call_arity_sound (req provided : Nat) (bridged : Bool)
    (h : fixtureSatisfied req provided bridged = true) :
    bridged = true ∨ req ≤ provided := by
  unfold fixtureSatisfied at h
  cases bridged with
  | true => exact Or.inl rfl
  | false => exact Or.inr (natLeBool_sound req provided h)
#print axioms thm11_fixture_call_arity_sound

/-- Theorem 12 (Universal): Zero-parameter top-level test functions satisfy direct 0-arg unittest invocation. -/
theorem thm12_fixture_zero_args_direct_call_ok (provided : Nat) :
    fixtureSatisfied 0 provided false = true := rfl
#print axioms thm12_fixture_zero_args_direct_call_ok

private theorem natLeBool_succ_self_false : ∀ k : Nat, natLeBool (k + 1) k = false
  | 0 => rfl
  | k + 1 => natLeBool_succ_self_false k

/-- Theorem 13 (Universal inductive): Calling a (k+1)-fixture test with only k args without a bridge is rejected. -/
theorem thm13_fixture_missing_args_unbridged_rejected (k : Nat) :
    fixtureSatisfied (k + 1) k false = false := by
  unfold fixtureSatisfied
  exact natLeBool_succ_self_false k
#print axioms thm13_fixture_missing_args_unbridged_rejected

private theorem eqSummary_sound (a b : ModuleParitySummary) (h : eqSummary a b = true) : a = b := by
  cases a with
  | mk u1 t1 o1 f1 i1 d1 =>
    cases b with
    | mk u2 t2 o2 f2 i2 d2 =>
      unfold eqSummary at h
      have h5 := bool_and_left h
      have h4 := bool_and_left h5
      have h3 := bool_and_left h4
      have h2 := bool_and_left h3
      have eu := eqNatBool_sound u1 u2 (bool_and_left h2)
      have et := eqNatBool_sound t1 t2 (bool_and_right h2)
      have eo := eqNatBool_sound o1 o2 (bool_and_right h3)
      have ef := eqNatBool_sound f1 f2 (bool_and_right h4)
      have ei := eqNatBool_sound i1 i2 (bool_and_right h5)
      have ed := eqNatBool_sound d1 d2 (bool_and_right h)
      subst eu; subst et; subst eo; subst ef; subst ei; subst ed
      rfl

/-- Theorem 14 (Universal inductive over List): Repo-wide v2 acceptance implies every member module passes v2. -/
theorem thm14_repo_all_modules_v2_sound :
    ∀ (ms : List ModuleParitySummary) (target : ModuleParitySummary),
      repoParityGateV2 ms = true ->
      memSummary target ms = true ->
      hardenedParityGateV2 target = true
  | [], _, _, hMem => nomatch hMem
  | m :: rest, target, hRepo, hMem => by
    unfold repoParityGateV2 at hRepo
    have hHead := bool_and_left hRepo
    have hTail := bool_and_right hRepo
    unfold memSummary at hMem
    cases hEq : eqSummary target m with
    | true =>
      have e := eqSummary_sound target m hEq
      rw [e]
      exact hHead
    | false =>
      rw [hEq] at hMem
      exact thm14_repo_all_modules_v2_sound rest target hTail hMem
#print axioms thm14_repo_all_modules_v2_sound

/-- Theorem 15 (Concrete witness via rfl): Legacy D4 Lean gate vacuously returns true when reqLean=true and hasToolchain=false. -/
theorem thm15_d4_legacy_lean_gate_vacuous_when_missing_toolchain :
    legacyLeanTestGate true false false = true := rfl
#print axioms thm15_d4_legacy_lean_gate_vacuous_when_missing_toolchain

/-- Theorem 16 (Universal): Hardened D4 Lean gate fails closed whenever reqLean=true and toolchain is absent. -/
theorem thm16_d4_hardened_lean_gate_fails_closed_missing_toolchain (replayOk : Bool) :
    hardenedLeanTestGate true false replayOk = false := rfl
#print axioms thm16_d4_hardened_lean_gate_fails_closed_missing_toolchain

/-- Theorem 17 (Universal): Hardened D4 Lean gate executes kernel replay opportunistically whenever toolchain is present. -/
theorem thm17_d4_hardened_lean_gate_runs_opportunistically (reqLean : Bool) :
    hardenedLeanTestGate reqLean true false = false
    ∧ hardenedLeanTestGate reqLean true true = true := ⟨rfl, rfl⟩
#print axioms thm17_d4_hardened_lean_gate_runs_opportunistically

/-- Theorem 18 (Universal): Dual-runner CI gate requires both unittest and pytest to succeed. -/
theorem thm18_d3_dual_runner_ci_strictly_stronger (u p : Bool)
    (h : dualRunnerCiGate u p = true) :
    u = true ∧ p = true :=
  ⟨bool_and_left h, bool_and_right h⟩
#print axioms thm18_d3_dual_runner_ci_strictly_stronger

/-- Theorem 19 (Concrete witness via rfl): def938f regression witness (unittest=true, pytest=false) is blocked by dualRunnerCiGate. -/
theorem thm19_d3_def938f_pytest_regression_blocked :
    dualRunnerCiGate true false = false := rfl
#print axioms thm19_d3_def938f_pytest_regression_blocked

/-- Theorem 20 (Universal): Every clean module with 1 <= unittestCases, topLevelDefs <= unittestCases, and zero defects is accepted. -/
theorem thm20_canonical_clean_module_accepted (c b : Nat)
    (hPos : 1 ≤ c) (hCard : b ≤ c) :
    hardenedParityGateV2
      { unittestCases := c
      , topLevelDefs := b
      , orphanTopDefs := 0
      , unbridgedFixtures := 0
      , unguardedPytestImports := 0
      , unguardedPytestDecorators := 0 } = true := by
  unfold hardenedParityGateV2
  have hp := natLeBool_complete 1 c hPos
  have hc := natLeBool_complete b c hCard
  rw [hp, hc]
  rfl
#print axioms thm20_canonical_clean_module_accepted

end ProofGatePytestUnittestParitySoundness
