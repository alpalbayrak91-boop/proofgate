/-
  ProofGateLoaderGuardVacuousSkipSoundness.lean
  Pure-Init Lean 4.36.0 Constructive Soundness Proofs for
  OP-K4-PG-LOADER-VACUOUS-SKIP-VENDI-V1 (EYLEM-31788-11301550 / KONU-4).

  Zero external imports, zero sorry, zero decide, and zero axioms
  (verified via #print axioms, lean --trust=0 -DwarningAsError=true, and leanchecker).
  SPDX-License-Identifier: MIT
-/
set_option autoImplicit false
set_option warningAsError true

namespace ProofGate.LoaderGuardVacuousSkip

/-- Tri-state test execution outcome distinguishing genuine Pass, genuine Skip, and Fail. -/
inductive Outcome : Type where
  | pass : Outcome
  | skip : Outcome
  | fail : Outcome

/-- Pure boolean equality on Outcome via single-scrutinee exhaustive match. -/
def outcomeEq (a b : Outcome) : Bool :=
  match a with
  | Outcome.pass =>
    match b with
    | Outcome.pass => true
    | Outcome.skip => false
    | Outcome.fail => false
  | Outcome.skip =>
    match b with
    | Outcome.pass => false
    | Outcome.skip => true
    | Outcome.fail => false
  | Outcome.fail =>
    match b with
    | Outcome.pass => false
    | Outcome.skip => false
    | Outcome.fail => true

/-- Count occurrences of a target Outcome in a run trace. -/
def countOutcome (target : Outcome) (xs : List Outcome) : Nat :=
  match xs with
  | [] => 0
  | x :: rest =>
    cond (outcomeEq x target) (countOutcome target rest + 1) (countOutcome target rest)

/-- Naive early-return guard (`if not hasDeps: return`) maps missing dependencies to Outcome.pass. -/
def evalMethodNaiveReturn (depsPresent : Bool) (bodyPasses : Bool) : Outcome :=
  cond depsPresent (cond bodyPasses Outcome.pass Outcome.fail) Outcome.pass

/-- Sound unittest.skipIf guard maps missing dependencies to Outcome.skip, never fake Outcome.pass. -/
def evalMethodSkipGuard (depsPresent : Bool) (bodyPasses : Bool) : Outcome :=
  cond depsPresent (cond bodyPasses Outcome.pass Outcome.fail) Outcome.skip

/-- Map a suite of method body pass flags under naive early-return semantics. -/
def runSuiteNaive (depsPresent : Bool) (bodies : List Bool) : List Outcome :=
  match bodies with
  | [] => []
  | b :: bs => evalMethodNaiveReturn depsPresent b :: runSuiteNaive depsPresent bs

/-- Map a suite of method body pass flags under sound unittest.skipIf semantics. -/
def runSuiteSkipIf (depsPresent : Bool) (bodies : List Bool) : List Outcome :=
  match bodies with
  | [] => []
  | b :: bs => evalMethodSkipGuard depsPresent b :: runSuiteSkipIf depsPresent bs

/-- Number of test items collected by stdlib unittest discover (TestCase methods only). -/
def unittestCollected (classCases : Nat) : Nat := classCases

/-- Number of test items collected by pytest (TestCase methods plus bare top-level def test_*). -/
def pytestCollected (classCases bareTopDefs : Nat) : Nat := classCases + bareTopDefs

/-- Loader safety predicate when optional modules are absent in the environment. -/
def loaderSafeWhenMissing (uncondOptionalImports : Nat) : Bool :=
  match uncondOptionalImports with
  | 0 => true
  | Nat.succ _ => false

/-- Cyclic-5 supermodular quadratic interaction over excess ring offsets d0..d4 in [0..40]. -/
def cyclic5Quad (d0 d1 d2 d3 d4 : Nat) : Nat :=
  2 * (d0 * d1 + d1 * d2 + d2 * d3 + d3 * d4 + d4 * d0)

/-- Constructive 5-ring readiness kernel on excess offsets d_i = s_i - 60 in [0..40]. -/
def lgv5RingExcessBps (d0 d1 d2 d3 d4 : Nat) : Nat :=
  7000 + 220 * (d0 + d1 + d2 + d3 + d4) + cyclic5Quad d0 d1 d2 d3 d4

/-- Full floor-guarded 5-ring score returning 0 on floor breach (< 60) and positive bps otherwise. -/
def lgv5RingGuardedNat (allAtLeast60 : Bool) (d0 d1 d2 d3 d4 : Nat) : Nat :=
  cond allAtLeast60 (lgv5RingExcessBps d0 d1 d2 d3 d4) 0

/-- Helper: single-element partition across the three disjoint Outcomes. -/
theorem single_outcome_partition (x : Outcome) (p s f : Nat) :
    (cond (outcomeEq x Outcome.pass) (p + 1) p)
      + (cond (outcomeEq x Outcome.skip) (s + 1) s)
      + (cond (outcomeEq x Outcome.fail) (f + 1) f)
    = p + s + f + 1 :=
  match x with
  | Outcome.pass =>
    calc (p + 1) + s + f
      _ = p + (1 + s) + f := by rw [Nat.add_assoc p 1 s]
      _ = p + (s + 1) + f := by rw [Nat.add_comm 1 s]
      _ = (p + s + 1) + f := by rw [← Nat.add_assoc p s 1]
      _ = p + s + (1 + f) := by rw [Nat.add_assoc (p + s) 1 f]
      _ = p + s + (f + 1) := by rw [Nat.add_comm 1 f]
      _ = p + s + f + 1   := by rw [← Nat.add_assoc (p + s) f 1]
  | Outcome.skip =>
    calc p + (s + 1) + f
      _ = (p + s + 1) + f := by rw [← Nat.add_assoc p s 1]
      _ = p + s + (1 + f) := by rw [Nat.add_assoc (p + s) 1 f]
      _ = p + s + (f + 1) := by rw [Nat.add_comm 1 f]
      _ = p + s + f + 1   := by rw [← Nat.add_assoc (p + s) f 1]
  | Outcome.fail => rfl

/-- Theorem 1: Tri-state outcome counts partition every execution trace of arbitrary length. -/
theorem thm01_outcome_partition_conservation (xs : List Outcome) :
    countOutcome Outcome.pass xs + countOutcome Outcome.skip xs + countOutcome Outcome.fail xs
      = xs.length :=
  match xs with
  | [] => rfl
  | x :: rest =>
    let ih := thm01_outcome_partition_conservation rest
    calc countOutcome Outcome.pass (x :: rest)
          + countOutcome Outcome.skip (x :: rest)
          + countOutcome Outcome.fail (x :: rest)
      _ = countOutcome Outcome.pass rest
          + countOutcome Outcome.skip rest
          + countOutcome Outcome.fail rest + 1 :=
        single_outcome_partition x
          (countOutcome Outcome.pass rest)
          (countOutcome Outcome.skip rest)
          (countOutcome Outcome.fail rest)
      _ = rest.length + 1 := by rw [ih]
      _ = (x :: rest).length := rfl

/-- Theorem 2: Exact 1-to-1 collection parity holds when bare top-level test defs equal zero. -/
theorem thm02_collection_bijection_at_zero_bare (classCases : Nat) :
    pytestCollected classCases 0 = unittestCollected classCases :=
  Nat.add_zero classCases

/-- Theorem 3: Mirroring TestCase methods with bare top-level defs doubles pytest collection. -/
theorem thm03_dual_shadow_doubles_pytest_count (classCases : Nat) :
    pytestCollected classCases classCases = unittestCollected classCases + classCases :=
  rfl

/-- Theorem 4: Any positive bare top-level shadow strictly inflates pytest count above unittest. -/
theorem thm04_positive_bare_defs_strictly_inflate (classCases extra : Nat) :
    unittestCollected classCases < pytestCollected classCases (Nat.succ extra) :=
  calc classCases
    _ < classCases + Nat.succ extra := Nat.lt_add_of_pos_right (Nat.zero_lt_succ extra)

/-- Theorem 5: Guarding all optional imports (uncond = 0) guarantees missing-module loader safety,
    whereas any positive unconditional optional import (Nat.succ k) fails loader safety. -/
theorem thm05_optional_import_guard_characterization (k : Nat) :
    loaderSafeWhenMissing 0 = true ∧ loaderSafeWhenMissing (Nat.succ k) = false :=
  And.intro rfl rfl

/-- Theorem 6: When dependencies are present, skipIf guard and naive guard are pointwise identical. -/
theorem thm06_skip_guard_agrees_when_deps_present (bodies : List Bool) :
    runSuiteSkipIf true bodies = runSuiteNaive true bodies :=
  match bodies with
  | [] => rfl
  | b :: bs => congrArg (List.cons (cond b Outcome.pass Outcome.fail)) (thm06_skip_guard_agrees_when_deps_present bs)

/-- Theorem 7: Naive early-return falsely certifies ALL n tests as Outcome.pass when deps are absent! -/
theorem thm07_naive_early_return_vacuous_pass_inflation (bodies : List Bool) :
    countOutcome Outcome.pass (runSuiteNaive false bodies) = bodies.length :=
  match bodies with
  | [] => rfl
  | _ :: bs =>
    calc countOutcome Outcome.pass (runSuiteNaive false bs) + 1
      _ = bs.length + 1 := congrArg (fun n => n + 1) (thm07_naive_early_return_vacuous_pass_inflation bs)

/-- Theorem 8: Sound skipIf certifies ZERO fake passes when optional dependencies are absent. -/
theorem thm08_skip_guard_zero_fake_pass_when_deps_missing (bodies : List Bool) :
    countOutcome Outcome.pass (runSuiteSkipIf false bodies) = 0 :=
  match bodies with
  | [] => rfl
  | _ :: bs => thm08_skip_guard_zero_fake_pass_when_deps_missing bs

/-- Theorem 9: Sound skipIf records exact skipped count = suite length and zero failures when deps missing. -/
theorem thm09_skip_guard_exact_skip_and_zero_fail_when_missing (bodies : List Bool) :
    countOutcome Outcome.skip (runSuiteSkipIf false bodies) = bodies.length
      ∧ countOutcome Outcome.fail (runSuiteSkipIf false bodies) = 0 :=
  match bodies with
  | [] => And.intro rfl rfl
  | _ :: bs =>
    let ih := thm09_skip_guard_exact_skip_and_zero_fail_when_missing bs
    And.intro (congrArg (fun n => n + 1) ih.left) ih.right

/-- Theorem 10: Minimum survival-floor witness at s = (60,60,60,60,60) -> d = (0,0,0,0,0) is 7000 bps,
    and every non-negative excess vector stays >= 7000 bps. -/
theorem thm10_lgv5ring_floor_lower_bound (d0 d1 d2 d3 d4 : Nat) :
    7000 ≤ lgv5RingExcessBps d0 d1 d2 d3 d4 :=
  calc 7000
    _ ≤ 7000 + (220 * (d0 + d1 + d2 + d3 + d4) + cyclic5Quad d0 d1 d2 d3 d4) := Nat.le_add_right 7000 _
    _ = lgv5RingExcessBps d0 d1 d2 d3 d4 := by
      rw [← Nat.add_assoc 7000 (220 * (d0 + d1 + d2 + d3 + d4)) (cyclic5Quad d0 d1 d2 d3 d4)]
      rfl

/-- Theorem 11: Floor breach (allAtLeast60 = false) strictly vetoes below any valid survival-floor run. -/
theorem thm11_lgv5ring_floor_breach_strict_separation (d0 d1 d2 d3 d4 e0 e1 e2 e3 e4 : Nat) :
    lgv5RingGuardedNat false d0 d1 d2 d3 d4 < lgv5RingGuardedNat true e0 e1 e2 e3 e4 :=
  Nat.lt_of_lt_of_le (by exact Nat.zero_lt_succ 6999) (thm10_lgv5ring_floor_lower_bound e0 e1 e2 e3 e4)

/-- Constructive left-distributivity helper a * (b + 1) = a * b + a via Nat.mul_succ (zero axioms). -/
theorem mul_add_one_right (a b : Nat) : a * (b + 1) = a * b + a :=
  Nat.mul_succ a b

/-- Constructive right-distributivity helper (b + 1) * a = b * a + a via Nat.succ_mul (zero axioms). -/
theorem add_one_mul_left (b a : Nat) : (b + 1) * a = b * a + a :=
  Nat.succ_mul b a

/-- Theorem 12: Unit increment in slot 0 increases 5-ring score by exactly 220 + 2*(d1 + d4) >= 220 bps. -/
theorem thm12_lgv5ring_slot0_exact_marginal_gain (d0 d1 d2 d3 d4 : Nat) :
    lgv5RingExcessBps (d0 + 1) d1 d2 d3 d4
      = lgv5RingExcessBps d0 d1 d2 d3 d4 + (220 + 2 * (d1 + d4)) :=
  let s := d0 + d1 + d2 + d3 + d4
  have hSum : (d0 + 1) + d1 + d2 + d3 + d4 = s + 1 := by
    calc (d0 + 1) + d1 + d2 + d3 + d4
      _ = d0 + (1 + d1) + d2 + d3 + d4 := by rw [Nat.add_assoc d0 1 d1]
      _ = d0 + (d1 + 1) + d2 + d3 + d4 := by rw [Nat.add_comm 1 d1]
      _ = (d0 + d1 + 1) + d2 + d3 + d4 := by rw [← Nat.add_assoc d0 d1 1]
      _ = d0 + d1 + (1 + d2) + d3 + d4 := by rw [Nat.add_assoc (d0 + d1) 1 d2]
      _ = d0 + d1 + (d2 + 1) + d3 + d4 := by rw [Nat.add_comm 1 d2]
      _ = (d0 + d1 + d2 + 1) + d3 + d4 := by rw [← Nat.add_assoc (d0 + d1) d2 1]
      _ = d0 + d1 + d2 + (1 + d3) + d4 := by rw [Nat.add_assoc (d0 + d1 + d2) 1 d3]
      _ = d0 + d1 + d2 + (d3 + 1) + d4 := by rw [Nat.add_comm 1 d3]
      _ = (d0 + d1 + d2 + d3 + 1) + d4 := by rw [← Nat.add_assoc (d0 + d1 + d2) d3 1]
      _ = d0 + d1 + d2 + d3 + (1 + d4) := by rw [Nat.add_assoc (d0 + d1 + d2 + d3) 1 d4]
      _ = d0 + d1 + d2 + d3 + (d4 + 1) := by rw [Nat.add_comm 1 d4]
      _ = s + 1 := by rw [← Nat.add_assoc (d0 + d1 + d2 + d3) d4 1]
  have hLin : 220 * ((d0 + 1) + d1 + d2 + d3 + d4) = 220 * s + 220 := by
    rw [hSum, Nat.mul_succ]
  have hQuadInner :
      (d0 + 1) * d1 + d1 * d2 + d2 * d3 + d3 * d4 + d4 * (d0 + 1)
        = (d0 * d1 + d1 * d2 + d2 * d3 + d3 * d4 + d4 * d0) + (d1 + d4) := by
    rw [Nat.succ_mul d0 d1, Nat.mul_succ d4 d0]
    calc (d0 * d1 + d1) + d1 * d2 + d2 * d3 + d3 * d4 + (d4 * d0 + d4)
      _ = d0 * d1 + (d1 + d1 * d2) + d2 * d3 + d3 * d4 + (d4 * d0 + d4) := by rw [Nat.add_assoc (d0 * d1) d1 (d1 * d2)]
      _ = d0 * d1 + (d1 * d2 + d1) + d2 * d3 + d3 * d4 + (d4 * d0 + d4) := by rw [Nat.add_comm d1 (d1 * d2)]
      _ = (d0 * d1 + d1 * d2 + d1) + d2 * d3 + d3 * d4 + (d4 * d0 + d4) := by rw [← Nat.add_assoc (d0 * d1) (d1 * d2) d1]
      _ = d0 * d1 + d1 * d2 + (d1 + d2 * d3) + d3 * d4 + (d4 * d0 + d4) := by rw [Nat.add_assoc (d0 * d1 + d1 * d2) d1 (d2 * d3)]
      _ = d0 * d1 + d1 * d2 + (d2 * d3 + d1) + d3 * d4 + (d4 * d0 + d4) := by rw [Nat.add_comm d1 (d2 * d3)]
      _ = (d0 * d1 + d1 * d2 + d2 * d3 + d1) + d3 * d4 + (d4 * d0 + d4) := by rw [← Nat.add_assoc (d0 * d1 + d1 * d2) (d2 * d3) d1]
      _ = d0 * d1 + d1 * d2 + d2 * d3 + (d1 + d3 * d4) + (d4 * d0 + d4) := by rw [Nat.add_assoc (d0 * d1 + d1 * d2 + d2 * d3) d1 (d3 * d4)]
      _ = d0 * d1 + d1 * d2 + d2 * d3 + (d3 * d4 + d1) + (d4 * d0 + d4) := by rw [Nat.add_comm d1 (d3 * d4)]
      _ = (d0 * d1 + d1 * d2 + d2 * d3 + d3 * d4) + d1 + (d4 * d0 + d4) := by rw [← Nat.add_assoc (d0 * d1 + d1 * d2 + d2 * d3) (d3 * d4) d1]
      _ = (d0 * d1 + d1 * d2 + d2 * d3 + d3 * d4) + (d1 + (d4 * d0 + d4)) := by rw [Nat.add_assoc _ d1 (d4 * d0 + d4)]
      _ = (d0 * d1 + d1 * d2 + d2 * d3 + d3 * d4) + ((d1 + d4 * d0) + d4) := by rw [← Nat.add_assoc d1 (d4 * d0) d4]
      _ = (d0 * d1 + d1 * d2 + d2 * d3 + d3 * d4) + ((d4 * d0 + d1) + d4) := by rw [Nat.add_comm d1 (d4 * d0)]
      _ = (d0 * d1 + d1 * d2 + d2 * d3 + d3 * d4) + (d4 * d0 + (d1 + d4)) := by rw [Nat.add_assoc (d4 * d0) d1 d4]
      _ = (d0 * d1 + d1 * d2 + d2 * d3 + d3 * d4 + d4 * d0) + (d1 + d4) := by rw [← Nat.add_assoc _ (d4 * d0) (d1 + d4)]
  have hTwoMul : ∀ x y : Nat, 2 * (x + y) = 2 * x + 2 * y := fun x y => by
    rw [Nat.succ_mul 1 (x + y), Nat.one_mul (x + y)]
    rw [Nat.succ_mul 1 x, Nat.one_mul x]
    rw [Nat.succ_mul 1 y, Nat.one_mul y]
    calc (x + y) + (x + y)
      _ = x + (y + (x + y)) := by rw [Nat.add_assoc x y (x + y)]
      _ = x + ((y + x) + y) := by rw [← Nat.add_assoc y x y]
      _ = x + ((x + y) + y) := by rw [Nat.add_comm y x]
      _ = x + (x + (y + y)) := by rw [Nat.add_assoc x y y]
      _ = (x + x) + (y + y) := by rw [← Nat.add_assoc x x (y + y)]
  have hQuad : cyclic5Quad (d0 + 1) d1 d2 d3 d4 = cyclic5Quad d0 d1 d2 d3 d4 + 2 * (d1 + d4) := by
    unfold cyclic5Quad
    rw [hQuadInner, hTwoMul]
  by
    unfold lgv5RingExcessBps
    rw [hLin, hQuad]
    calc 7000 + (220 * s + 220) + (cyclic5Quad d0 d1 d2 d3 d4 + 2 * (d1 + d4))
      _ = (7000 + 220 * s) + 220 + (cyclic5Quad d0 d1 d2 d3 d4 + 2 * (d1 + d4)) := by rw [← Nat.add_assoc 7000 (220 * s) 220]
      _ = (7000 + 220 * s) + (220 + (cyclic5Quad d0 d1 d2 d3 d4 + 2 * (d1 + d4))) := by rw [Nat.add_assoc (7000 + 220 * s) 220 _]
      _ = (7000 + 220 * s) + ((220 + cyclic5Quad d0 d1 d2 d3 d4) + 2 * (d1 + d4)) := by rw [← Nat.add_assoc 220 (cyclic5Quad d0 d1 d2 d3 d4) _]
      _ = (7000 + 220 * s) + ((cyclic5Quad d0 d1 d2 d3 d4 + 220) + 2 * (d1 + d4)) := by rw [Nat.add_comm 220 (cyclic5Quad d0 d1 d2 d3 d4)]
      _ = (7000 + 220 * s) + (cyclic5Quad d0 d1 d2 d3 d4 + (220 + 2 * (d1 + d4))) := by rw [Nat.add_assoc (cyclic5Quad d0 d1 d2 d3 d4) 220 _]
      _ = (7000 + 220 * s + cyclic5Quad d0 d1 d2 d3 d4) + (220 + 2 * (d1 + d4)) := by rw [← Nat.add_assoc (7000 + 220 * s) (cyclic5Quad d0 d1 d2 d3 d4) _]

/-- Theorem 13: Strict monotonicity in slot 0 for all excess vectors. -/
theorem thm13_lgv5ring_strict_monotone_slot0 (d0 d1 d2 d3 d4 : Nat) :
    lgv5RingExcessBps d0 d1 d2 d3 d4 < lgv5RingExcessBps (d0 + 1) d1 d2 d3 d4 := by
  rw [thm12_lgv5ring_slot0_exact_marginal_gain]
  have hPos : 0 < 220 + 2 * (d1 + d4) := by
    rw [Nat.add_comm 220 (2 * (d1 + d4))]
    exact Nat.zero_lt_succ (2 * (d1 + d4) + 219)
  exact Nat.lt_add_of_pos_right hPos

/-- Theorem 14: Cyclic rotation invariance of the 5-ring readiness kernel (D_5 cyclic generator). -/
theorem thm14_lgv5ring_cyclic_shift_invariance (d0 d1 d2 d3 d4 : Nat) :
    lgv5RingExcessBps d1 d2 d3 d4 d0 = lgv5RingExcessBps d0 d1 d2 d3 d4 :=
  have hCycle5 : ∀ a b c d e : Nat, (((b + c) + d) + e) + a = (((a + b) + c) + d) + e := fun a b c d e => by
    calc (((b + c) + d) + e) + a
      _ = a + (((b + c) + d) + e) := by rw [Nat.add_comm _ a]
      _ = (a + ((b + c) + d)) + e := by rw [← Nat.add_assoc a ((b + c) + d) e]
      _ = ((a + (b + c)) + d) + e := by rw [← Nat.add_assoc a (b + c) d]
      _ = (((a + b) + c) + d) + e := by rw [← Nat.add_assoc a b c]
  by
    unfold lgv5RingExcessBps cyclic5Quad
    rw [hCycle5 d0 d1 d2 d3 d4]
    rw [hCycle5 (d0 * d1) (d1 * d2) (d2 * d3) (d3 * d4) (d4 * d0)]

/-- Theorem 15: Adjacent mixed discrete Hessian between slot 0 and slot 1 is identically +2 bps
    (expressed subtraction-free: f(d0+1,d1+1) + f(d0,d1) = f(d0+1,d1) + f(d0,d1+1) + 2). -/
theorem thm15_lgv5ring_adjacent_supermodular_hessian_eq_2 (d0 d1 d2 d3 d4 : Nat) :
    lgv5RingExcessBps (d0 + 1) (d1 + 1) d2 d3 d4 + lgv5RingExcessBps d0 d1 d2 d3 d4
      = lgv5RingExcessBps (d0 + 1) d1 d2 d3 d4 + lgv5RingExcessBps d0 (d1 + 1) d2 d3 d4 + 2 := by
  rw [thm12_lgv5ring_slot0_exact_marginal_gain d0 (d1 + 1) d2 d3 d4]
  rw [thm12_lgv5ring_slot0_exact_marginal_gain d0 d1 d2 d3 d4]
  have hGainStep : 220 + 2 * ((d1 + 1) + d4) = (220 + 2 * (d1 + d4)) + 2 := by
    have hInner : (d1 + 1) + d4 = (d1 + d4) + 1 := by
      rw [Nat.add_assoc d1 1 d4, Nat.add_comm 1 d4, ← Nat.add_assoc d1 d4 1]
    rw [hInner, Nat.mul_succ 2 (d1 + d4), ← Nat.add_assoc 220 (2 * (d1 + d4)) 2]
  rw [hGainStep]
  let A := lgv5RingExcessBps d0 (d1 + 1) d2 d3 d4
  let B := lgv5RingExcessBps d0 d1 d2 d3 d4
  let G := 220 + 2 * (d1 + d4)
  calc (A + (G + 2)) + B
    _ = A + ((G + 2) + B) := by rw [Nat.add_assoc A (G + 2) B]
    _ = A + (B + (G + 2)) := by rw [Nat.add_comm (G + 2) B]
    _ = A + ((B + G) + 2) := by rw [← Nat.add_assoc B G 2]
    _ = (A + (B + G)) + 2 := by rw [← Nat.add_assoc A (B + G) 2]
    _ = ((B + G) + A) + 2 := by rw [Nat.add_comm A (B + G)]

/-- Theorem 16: Non-adjacent mixed discrete Hessian between slot 0 and slot 2 is identically 0 bps
    (expressed subtraction-free: f(d0+1,d1,d2+1) + f(d0,d1,d2) = f(d0+1,d1,d2) + f(d0,d1,d2+1)). -/
theorem thm16_lgv5ring_nonadjacent_hessian_eq_0 (d0 d1 d2 d3 d4 : Nat) :
    lgv5RingExcessBps (d0 + 1) d1 (d2 + 1) d3 d4 + lgv5RingExcessBps d0 d1 d2 d3 d4
      = lgv5RingExcessBps (d0 + 1) d1 d2 d3 d4 + lgv5RingExcessBps d0 d1 (d2 + 1) d3 d4 := by
  rw [thm12_lgv5ring_slot0_exact_marginal_gain d0 d1 (d2 + 1) d3 d4]
  rw [thm12_lgv5ring_slot0_exact_marginal_gain d0 d1 d2 d3 d4]
  let A := lgv5RingExcessBps d0 d1 (d2 + 1) d3 d4
  let B := lgv5RingExcessBps d0 d1 d2 d3 d4
  let G := 220 + 2 * (d1 + d4)
  calc (A + G) + B
    _ = A + (G + B) := by rw [Nat.add_assoc A G B]
    _ = A + (B + G) := by rw [Nat.add_comm G B]
    _ = (B + G) + A := by rw [Nat.add_comm A (B + G)]

#print axioms single_outcome_partition
#print axioms mul_add_one_right
#print axioms add_one_mul_left
#print axioms thm01_outcome_partition_conservation
#print axioms thm02_collection_bijection_at_zero_bare
#print axioms thm03_dual_shadow_doubles_pytest_count
#print axioms thm04_positive_bare_defs_strictly_inflate
#print axioms thm05_optional_import_guard_characterization
#print axioms thm06_skip_guard_agrees_when_deps_present
#print axioms thm07_naive_early_return_vacuous_pass_inflation
#print axioms thm08_skip_guard_zero_fake_pass_when_deps_missing
#print axioms thm09_skip_guard_exact_skip_and_zero_fail_when_missing
#print axioms thm10_lgv5ring_floor_lower_bound
#print axioms thm11_lgv5ring_floor_breach_strict_separation
#print axioms thm12_lgv5ring_slot0_exact_marginal_gain
#print axioms thm13_lgv5ring_strict_monotone_slot0
#print axioms thm14_lgv5ring_cyclic_shift_invariance
#print axioms thm15_lgv5ring_adjacent_supermodular_hessian_eq_2
/-- Intra-method `try ... except ModuleNotFoundError: return None` maps missing deps to fake Outcome.pass. -/
def evalMethodIntraExceptReturn (depsPresent : Bool) (bodyPasses : Bool) : Outcome :=
  match depsPresent with
  | true => cond bodyPasses Outcome.pass Outcome.fail
  | false => Outcome.pass

/-- Suite execution under intra-method `except ModuleNotFoundError: return None` anti-pattern. -/
def runSuiteIntraExceptReturn (depsPresent : Bool) (bodies : List Bool) : List Outcome :=
  match bodies with
  | [] => []
  | b :: bs => evalMethodIntraExceptReturn depsPresent b :: runSuiteIntraExceptReturn depsPresent bs

/-- Theorem 17: Intra-method `except ModuleNotFoundError: return None` fabricates `bodies.length` fake passes
    when dependencies are absent, whereas sound `skipIf` certifies zero fake passes. -/
theorem thm17_intra_except_return_vacuous_pass_equivalence (bodies : List Bool) :
    countOutcome Outcome.pass (runSuiteIntraExceptReturn false bodies) = bodies.length
      ∧ countOutcome Outcome.pass (runSuiteSkipIf false bodies) = 0 :=
  match bodies with
  | [] => And.intro rfl rfl
  | _ :: bs =>
    let ih := thm17_intra_except_return_vacuous_pass_equivalence bs
    And.intro (congrArg (fun n => n + 1) ih.left) ih.right

/-- Theorem 18: Full D_5 dihedral reflection symmetry of the 5-ring readiness kernel. -/
theorem thm18_lgv5ring_dihedral_reflection_invariance (d0 d1 d2 d3 d4 : Nat) :
    lgv5RingExcessBps d4 d3 d2 d1 d0 = lgv5RingExcessBps d0 d1 d2 d3 d4 :=
  have hRev5 : ∀ a b c d e : Nat, (((e + d) + c) + b) + a = (((a + b) + c) + d) + e := fun a b c d e => by
    calc (((e + d) + c) + b) + a
      _ = a + (((e + d) + c) + b) := by rw [Nat.add_comm _ a]
      _ = a + (b + ((e + d) + c)) := by rw [Nat.add_comm ((e + d) + c) b]
      _ = (a + b) + ((e + d) + c) := by rw [← Nat.add_assoc a b ((e + d) + c)]
      _ = (a + b) + (c + (e + d)) := by rw [Nat.add_comm (e + d) c]
      _ = ((a + b) + c) + (e + d) := by rw [← Nat.add_assoc (a + b) c (e + d)]
      _ = ((a + b) + c) + (d + e) := by rw [Nat.add_comm e d]
      _ = (((a + b) + c) + d) + e := by rw [← Nat.add_assoc ((a + b) + c) d e]
  have hRev4 : ∀ a b c d : Nat, ((d + c) + b) + a = ((a + b) + c) + d := fun a b c d => by
    calc ((d + c) + b) + a
      _ = a + ((d + c) + b) := by rw [Nat.add_comm _ a]
      _ = a + (b + (d + c)) := by rw [Nat.add_comm (d + c) b]
      _ = (a + b) + (d + c) := by rw [← Nat.add_assoc a b (d + c)]
      _ = (a + b) + (c + d) := by rw [Nat.add_comm d c]
      _ = ((a + b) + c) + d := by rw [← Nat.add_assoc (a + b) c d]
  by
    unfold lgv5RingExcessBps cyclic5Quad
    rw [hRev5 d0 d1 d2 d3 d4]
    rw [Nat.mul_comm d4 d3, Nat.mul_comm d3 d2, Nat.mul_comm d2 d1, Nat.mul_comm d1 d0, Nat.mul_comm d0 d4]
    rw [hRev4 (d0 * d1) (d1 * d2) (d2 * d3) (d3 * d4)]

#print axioms thm16_lgv5ring_nonadjacent_hessian_eq_0
#print axioms thm17_intra_except_return_vacuous_pass_equivalence
#print axioms thm18_lgv5ring_dihedral_reflection_invariance

end ProofGate.LoaderGuardVacuousSkip
