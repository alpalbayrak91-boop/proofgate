-- SPDX-License-Identifier: MIT
set_option autoImplicit false
set_option warningAsError true

namespace ProofGateActionRunnerV2Hardened

/-!
# ProofGate ActionRunner v2.0.0 Hardened Gate Soundness (Lean 4.36.0 Pure-Init)
Formally verifies the 6 structural closure invariants (PG-ACT-V2-D1..D6) and
the Pure-AST 6-ring supermodular certification gate mirrored in
`proofgate/action_runner_v2_hardened_gate.py`.
-/

/-- D1: Safe CLI return code predicate (blocks bool coercion, SystemExit(0), negative/exception). -/
def safeCliPass (isBool : Bool) (isHelpFlag : Bool) (isSysExitZero : Bool) (isUnhandledExc : Bool) (rc : Int) : Bool :=
  (!isBool) && (!isHelpFlag) && (!isSysExitZero) && (!isUnhandledExc) && decide (rc == 0)

theorem T01_d1_bool_or_help_or_sysexit0_never_passes
    (b h s e : Bool) (rc : Int)
    (hv : b = true ∨ h = true ∨ s = true ∨ e = true) :
    safeCliPass b h s e rc = false := by
  rcases hv with rfl | rfl | rfl | rfl <;> simp [safeCliPass]

/-- D2: Strict ASCII decimal TCP port bounds and Cloud Run HTTP/CLI conflict veto. -/
def validAsciiTcpPort (isAsciiDigitsOnly : Bool) (hasLeadingZero : Bool) (port : Nat) : Bool :=
  isAsciiDigitsOnly && (!hasLeadingZero) && decide (1 ≤ port ∧ port ≤ 65535)

def httpCliConflictFree (httpMode : Bool) (hasTarget : Bool) : Bool :=
  !(httpMode && hasTarget)

theorem T02_d2_non_ascii_or_leading_zero_or_oob_port_rejected
    (asc lz : Bool) (p : Nat)
    (hv : asc = false ∨ lz = true ∨ p = 0 ∨ p ≥ 65536) :
    validAsciiTcpPort asc lz p = false := by
  rcases hv with rfl | rfl | rfl | hp
  · simp [validAsciiTcpPort]
  · simp [validAsciiTcpPort]
  · simp [validAsciiTcpPort]
  · unfold validAsciiTcpPort
    have hdec : decide (1 ≤ p ∧ p ≤ 65535) = false := decide_eq_false (by omega)
    simp [hdec]

theorem T03_d2_http_cli_conflict_veto :
    httpCliConflictFree true true = false := by
  decide

/-- D3: Safe path and SARIF-mode compatibility predicate. -/
def safePathAndSarif (startsDash hasCtrl hasDotDot escapesRoot sarifRequested sarifSupported : Bool) : Bool :=
  (!startsDash) && (!hasCtrl) && (!hasDotDot) && (!escapesRoot) && ((!sarifRequested) || sarifSupported)

theorem T04_d3_traversal_or_unsupported_sarif_rejected
    (d c dd esc sr ss : Bool)
    (hv : d = true ∨ c = true ∨ dd = true ∨ esc = true ∨ (sr = true ∧ ss = false)) :
    safePathAndSarif d c dd esc sr ss = false := by
  rcases hv with rfl | rfl | rfl | rfl | ⟨rfl, rfl⟩ <;> simp [safePathAndSarif]

/-- D4: Mode/format compatibility matrix predicate. -/
def modeFormatCompatible (modeKnown fmtKnown pairAllowed : Bool) : Bool :=
  modeKnown && fmtKnown && pairAllowed

theorem T05_d4_incompatible_format_rejected (mk fk : Bool) :
    modeFormatCompatible mk fk false = false := by
  cases mk <;> cases fk <;> decide

/-- D5: spec-diff distinct-inode, regular-file, and size-cap predicate. -/
def specDiffInputValid (bothRegular sameInode : Bool) (baseBytes candBytes maxBytes : Nat) : Bool :=
  bothRegular && (!sameInode) && decide (baseBytes ≤ maxBytes ∧ candBytes ≤ maxBytes)

theorem T06_d5_self_alias_or_oversize_rejected
    (reg same : Bool) (b c m : Nat)
    (hv : reg = false ∨ same = true ∨ b > m ∨ c > m) :
    specDiffInputValid reg same b c m = false := by
  rcases hv with rfl | rfl | hb | hc
  · simp [specDiffInputValid]
  · simp [specDiffInputValid]
  · unfold specDiffInputValid
    have hdec : decide (b ≤ m ∧ c ≤ m) = false := decide_eq_false (by omega)
    simp [hdec]
  · unfold specDiffInputValid
    have hdec : decide (b ≤ m ∧ c ≤ m) = false := decide_eq_false (by omega)
    simp [hdec]

/-- D6: Unauthorized --self-test opt-in gate. -/
def selfTestAuthorized (isSelfTest modeAllowsSelfTest explicitOptIn : Bool) : Bool :=
  (!isSelfTest) || (modeAllowsSelfTest && explicitOptIn)

theorem T07_d6_unoptin_selftest_rejected (ma : Bool) :
    selfTestAuthorized true ma false = false := by
  cases ma <;> decide

/-- Pure-AST 6-ring supermodular gate mirroring `proofgate_action_runner_v2_6ring_gate_bps`. -/
def ringInBounds (r : Int) : Bool :=
  decide (0 ≤ r ∧ r ≤ 100)

def ringPasses (r : Int) : Bool :=
  decide (60 ≤ r ∧ r ≤ 100)

def actionRunnerV2GateBps (r1 r2 r3 r4 r5 r6 : Int) : Int :=
  if !(ringInBounds r1 && ringInBounds r2 && ringInBounds r3 && ringInBounds r4 && ringInBounds r5 && ringInBounds r6) then
    -31400
  else if !(ringPasses r1 && ringPasses r2 && ringPasses r3 && ringPasses r4 && ringPasses r5 && ringPasses r6) then
    -27400
  else
    let d1 := r1 - 60
    let d2 := r2 - 60
    let d3 := r3 - 60
    let d4 := r4 - 60
    let d5 := r5 - 60
    let d6 := r6 - 60
    5400 + 170 * (d1 + d2 + d3 + d4 + d5 + d6) +
      2 * (d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d6 + d6 * d1)

theorem pass_implies_bounds {r : Int} (h : 60 ≤ r ∧ r ≤ 100) :
    ringInBounds r = true ∧ ringPasses r = true := by
  constructor
  · unfold ringInBounds; exact decide_eq_true (by omega)
  · unfold ringPasses; exact decide_eq_true (by omega)

theorem mul_bound_40 {x y : Int} (hx : 0 ≤ x ∧ x ≤ 40) (hy : 0 ≤ y ∧ y ≤ 40) :
    0 ≤ x * y ∧ x * y ≤ 1600 := by
  constructor
  · exact Int.mul_nonneg hx.1 hy.1
  · have h1 : x * y ≤ 40 * y := Int.mul_le_mul_of_nonneg_right hx.2 hy.1
    have h2 : 40 * y ≤ 40 * 40 := Int.mul_le_mul_of_nonneg_left hy.2 (by omega)
    omega

theorem bilinear_hessian_one (a b : Int) :
    (a + 1) * (b + 1) - (a + 1) * b - a * (b + 1) + a * b = 1 := by
  have h1 : (a + 1) * (b + 1) = a * b + a + b + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
    omega
  have h2 : (a + 1) * b = a * b + b := by
    rw [Int.add_mul, Int.one_mul]
  have h3 : a * (b + 1) = a * b + a := by
    rw [Int.mul_add, Int.mul_one]
  omega

theorem T08_gate_min_pass_exact :
    actionRunnerV2GateBps 60 60 60 60 60 60 = 5400 := by
  decide

theorem T09_gate_lock80_exact :
    actionRunnerV2GateBps 80 80 80 80 80 80 = 30600 := by
  decide

theorem T10_gate_max_pass_exact :
    actionRunnerV2GateBps 100 100 100 100 100 100 = 65400 := by
  decide

theorem T11_gate_ood_veto (r1 r2 r3 r4 r5 r6 : Int)
    (hood : ringInBounds r1 = false ∨ ringInBounds r2 = false ∨ ringInBounds r3 = false ∨
            ringInBounds r4 = false ∨ ringInBounds r5 = false ∨ ringInBounds r6 = false) :
    actionRunnerV2GateBps r1 r2 r3 r4 r5 r6 = -31400 := by
  rcases hood with h | h | h | h | h | h <;> simp [actionRunnerV2GateBps, h]

theorem T12_gate_below60_veto (r1 r2 r3 r4 r5 r6 : Int)
    (hb : ringInBounds r1 = true ∧ ringInBounds r2 = true ∧ ringInBounds r3 = true ∧
          ringInBounds r4 = true ∧ ringInBounds r5 = true ∧ ringInBounds r6 = true)
    (hf : ringPasses r1 = false ∨ ringPasses r2 = false ∨ ringPasses r3 = false ∨
          ringPasses r4 = false ∨ ringPasses r5 = false ∨ ringPasses r6 = false) :
    actionRunnerV2GateBps r1 r2 r3 r4 r5 r6 = -27400 := by
  rcases hb with ⟨b1, b2, b3, b4, b5, b6⟩
  rcases hf with h | h | h | h | h | h <;> simp [actionRunnerV2GateBps, b1, b2, b3, b4, b5, b6, h]

theorem T13_gate_pass_bounds (r1 r2 r3 r4 r5 r6 : Int)
    (h1 : 60 ≤ r1 ∧ r1 ≤ 100) (h2 : 60 ≤ r2 ∧ r2 ≤ 100) (h3 : 60 ≤ r3 ∧ r3 ≤ 100)
    (h4 : 60 ≤ r4 ∧ r4 ≤ 100) (h5 : 60 ≤ r5 ∧ r5 ≤ 100) (h6 : 60 ≤ r6 ∧ r6 ≤ 100) :
    5400 ≤ actionRunnerV2GateBps r1 r2 r3 r4 r5 r6 ∧
    actionRunnerV2GateBps r1 r2 r3 r4 r5 r6 ≤ 65400 := by
  obtain ⟨b1, p1⟩ := pass_implies_bounds h1
  obtain ⟨b2, p2⟩ := pass_implies_bounds h2
  obtain ⟨b3, p3⟩ := pass_implies_bounds h3
  obtain ⟨b4, p4⟩ := pass_implies_bounds h4
  obtain ⟨b5, p5⟩ := pass_implies_bounds h5
  obtain ⟨b6, p6⟩ := pass_implies_bounds h6
  simp only [actionRunnerV2GateBps, b1, b2, b3, b4, b5, b6, p1, p2, p3, p4, p5, p6, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have q12 := mul_bound_40 (by omega : 0 ≤ r1 - 60 ∧ r1 - 60 ≤ 40) (by omega : 0 ≤ r2 - 60 ∧ r2 - 60 ≤ 40)
  have q23 := mul_bound_40 (by omega : 0 ≤ r2 - 60 ∧ r2 - 60 ≤ 40) (by omega : 0 ≤ r3 - 60 ∧ r3 - 60 ≤ 40)
  have q34 := mul_bound_40 (by omega : 0 ≤ r3 - 60 ∧ r3 - 60 ≤ 40) (by omega : 0 ≤ r4 - 60 ∧ r4 - 60 ≤ 40)
  have q45 := mul_bound_40 (by omega : 0 ≤ r4 - 60 ∧ r4 - 60 ≤ 40) (by omega : 0 ≤ r5 - 60 ∧ r5 - 60 ≤ 40)
  have q56 := mul_bound_40 (by omega : 0 ≤ r5 - 60 ∧ r5 - 60 ≤ 40) (by omega : 0 ≤ r6 - 60 ∧ r6 - 60 ≤ 40)
  have q61 := mul_bound_40 (by omega : 0 ≤ r6 - 60 ∧ r6 - 60 ≤ 40) (by omega : 0 ≤ r1 - 60 ∧ r1 - 60 ≤ 40)
  omega

theorem T14_gate_noncompensatory_separation
    (p1 p2 p3 p4 p5 p6 f1 f2 f3 f4 f5 f6 : Int)
    (h1 : 60 ≤ p1 ∧ p1 ≤ 100) (h2 : 60 ≤ p2 ∧ p2 ≤ 100) (h3 : 60 ≤ p3 ∧ p3 ≤ 100)
    (h4 : 60 ≤ p4 ∧ p4 ≤ 100) (h5 : 60 ≤ p5 ∧ p5 ≤ 100) (h6 : 60 ≤ p6 ∧ p6 ≤ 100)
    (hfail : (ringPasses f1 && ringPasses f2 && ringPasses f3 && ringPasses f4 && ringPasses f5 && ringPasses f6) = false) :
    actionRunnerV2GateBps p1 p2 p3 p4 p5 p6 - actionRunnerV2GateBps f1 f2 f3 f4 f5 f6 ≥ 32800 := by
  have hp := (T13_gate_pass_bounds p1 p2 p3 p4 p5 p6 h1 h2 h3 h4 h5 h6).1
  have hf : actionRunnerV2GateBps f1 f2 f3 f4 f5 f6 ≤ -27400 := by
    unfold actionRunnerV2GateBps
    cases hbd : (ringInBounds f1 && ringInBounds f2 && ringInBounds f3 && ringInBounds f4 && ringInBounds f5 && ringInBounds f6)
    · simp only [Bool.not_false, ↓reduceIte]; omega
    · simp only [hfail, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]; omega
  omega

theorem T15_gate_unit_step_r1_monotone (r1 r2 r3 r4 r5 r6 : Int)
    (h1 : 60 ≤ r1 ∧ r1 ≤ 99) (h2 : 60 ≤ r2 ∧ r2 ≤ 100) (h3 : 60 ≤ r3 ∧ r3 ≤ 100)
    (h4 : 60 ≤ r4 ∧ r4 ≤ 100) (h5 : 60 ≤ r5 ∧ r5 ≤ 100) (h6 : 60 ≤ r6 ∧ r6 ≤ 100) :
    actionRunnerV2GateBps (r1 + 1) r2 r3 r4 r5 r6 - actionRunnerV2GateBps r1 r2 r3 r4 r5 r6 ≥ 170 := by
  obtain ⟨b1, p1⟩ := pass_implies_bounds (by omega : 60 ≤ r1 ∧ r1 ≤ 100)
  obtain ⟨b1s, p1s⟩ := pass_implies_bounds (by omega : 60 ≤ r1 + 1 ∧ r1 + 1 ≤ 100)
  obtain ⟨b2, p2⟩ := pass_implies_bounds h2
  obtain ⟨b3, p3⟩ := pass_implies_bounds h3
  obtain ⟨b4, p4⟩ := pass_implies_bounds h4
  obtain ⟨b5, p5⟩ := pass_implies_bounds h5
  obtain ⟨b6, p6⟩ := pass_implies_bounds h6
  simp only [actionRunnerV2GateBps, b1, b1s, b2, b3, b4, b5, b6, p1, p1s, p2, p3, p4, p5, p6, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have heq : (r1 + 1 - 60) * (r2 - 60) - (r1 - 60) * (r2 - 60) = r2 - 60 := by
    have hsub : r1 + 1 - 60 = (r1 - 60) + 1 := by omega
    rw [hsub, Int.add_mul, Int.one_mul]
    omega
  have heq6 : (r6 - 60) * (r1 + 1 - 60) - (r6 - 60) * (r1 - 60) = r6 - 60 := by
    have hsub : r1 + 1 - 60 = (r1 - 60) + 1 := by omega
    rw [hsub, Int.mul_add, Int.mul_one]
    omega
  omega

theorem T16_gate_hessian_edge12_exact (r1 r2 r3 r4 r5 r6 : Int)
    (h1 : 60 ≤ r1 ∧ r1 ≤ 99) (h2 : 60 ≤ r2 ∧ r2 ≤ 99) (h3 : 60 ≤ r3 ∧ r3 ≤ 100)
    (h4 : 60 ≤ r4 ∧ r4 ≤ 100) (h5 : 60 ≤ r5 ∧ r5 ≤ 100) (h6 : 60 ≤ r6 ∧ r6 ≤ 100) :
    actionRunnerV2GateBps (r1 + 1) (r2 + 1) r3 r4 r5 r6 -
    actionRunnerV2GateBps (r1 + 1) r2 r3 r4 r5 r6 -
    actionRunnerV2GateBps r1 (r2 + 1) r3 r4 r5 r6 +
    actionRunnerV2GateBps r1 r2 r3 r4 r5 r6 = 2 := by
  obtain ⟨b1, p1⟩ := pass_implies_bounds (by omega : 60 ≤ r1 ∧ r1 ≤ 100)
  obtain ⟨b1s, p1s⟩ := pass_implies_bounds (by omega : 60 ≤ r1 + 1 ∧ r1 + 1 ≤ 100)
  obtain ⟨b2, p2⟩ := pass_implies_bounds (by omega : 60 ≤ r2 ∧ r2 ≤ 100)
  obtain ⟨b2s, p2s⟩ := pass_implies_bounds (by omega : 60 ≤ r2 + 1 ∧ r2 + 1 ≤ 100)
  obtain ⟨b3, p3⟩ := pass_implies_bounds h3
  obtain ⟨b4, p4⟩ := pass_implies_bounds h4
  obtain ⟨b5, p5⟩ := pass_implies_bounds h5
  obtain ⟨b6, p6⟩ := pass_implies_bounds h6
  simp only [actionRunnerV2GateBps, b1, b1s, b2, b2s, b3, b4, b5, b6, p1, p1s, p2, p2s, p3, p4, p5, p6, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hmul : (r1 + 1 - 60) * (r2 + 1 - 60) - (r1 + 1 - 60) * (r2 - 60) - (r1 - 60) * (r2 + 1 - 60) + (r1 - 60) * (r2 - 60) = 1 := by
    have hs1 : r1 + 1 - 60 = (r1 - 60) + 1 := by omega
    have hs2 : r2 + 1 - 60 = (r2 - 60) + 1 := by omega
    rw [hs1, hs2]
    exact bilinear_hessian_one (r1 - 60) (r2 - 60)
  omega

theorem T17_gate_cyclic_symmetry (r1 r2 r3 r4 r5 r6 : Int) :
    actionRunnerV2GateBps r1 r2 r3 r4 r5 r6 = actionRunnerV2GateBps r2 r3 r4 r5 r6 r1 := by
  unfold actionRunnerV2GateBps
  have hb : (ringInBounds r1 && ringInBounds r2 && ringInBounds r3 && ringInBounds r4 && ringInBounds r5 && ringInBounds r6) =
            (ringInBounds r2 && ringInBounds r3 && ringInBounds r4 && ringInBounds r5 && ringInBounds r6 && ringInBounds r1) := by
    cases ringInBounds r1 <;> cases ringInBounds r2 <;> cases ringInBounds r3 <;>
      cases ringInBounds r4 <;> cases ringInBounds r5 <;> cases ringInBounds r6 <;> rfl
  have hp : (ringPasses r1 && ringPasses r2 && ringPasses r3 && ringPasses r4 && ringPasses r5 && ringPasses r6) =
            (ringPasses r2 && ringPasses r3 && ringPasses r4 && ringPasses r5 && ringPasses r6 && ringPasses r1) := by
    cases ringPasses r1 <;> cases ringPasses r2 <;> cases ringPasses r3 <;>
      cases ringPasses r4 <;> cases ringPasses r5 <;> cases ringPasses r6 <;> rfl
  rw [hb, hp]
  split
  · rfl
  · split
    · rfl
    · dsimp only
      omega

theorem T18_gate_hessian_edge61_exact (r1 r2 r3 r4 r5 r6 : Int)
    (h1 : 60 ≤ r1 ∧ r1 ≤ 99) (h2 : 60 ≤ r2 ∧ r2 ≤ 100) (h3 : 60 ≤ r3 ∧ r3 ≤ 100)
    (h4 : 60 ≤ r4 ∧ r4 ≤ 100) (h5 : 60 ≤ r5 ∧ r5 ≤ 100) (h6 : 60 ≤ r6 ∧ r6 ≤ 99) :
    actionRunnerV2GateBps (r1 + 1) r2 r3 r4 r5 (r6 + 1) -
    actionRunnerV2GateBps (r1 + 1) r2 r3 r4 r5 r6 -
    actionRunnerV2GateBps r1 r2 r3 r4 r5 (r6 + 1) +
    actionRunnerV2GateBps r1 r2 r3 r4 r5 r6 = 2 := by
  have hsym := T16_gate_hessian_edge12_exact r6 r1 r2 r3 r4 r5 h6 h1 h2 h3 h4 h5
  have c1 : actionRunnerV2GateBps (r1 + 1) r2 r3 r4 r5 (r6 + 1) = actionRunnerV2GateBps (r6 + 1) (r1 + 1) r2 r3 r4 r5 := by
    have := T17_gate_cyclic_symmetry (r6 + 1) (r1 + 1) r2 r3 r4 r5
    exact this.symm
  have c2 : actionRunnerV2GateBps (r1 + 1) r2 r3 r4 r5 r6 = actionRunnerV2GateBps r6 (r1 + 1) r2 r3 r4 r5 := by
    have := T17_gate_cyclic_symmetry r6 (r1 + 1) r2 r3 r4 r5
    exact this.symm
  have c3 : actionRunnerV2GateBps r1 r2 r3 r4 r5 (r6 + 1) = actionRunnerV2GateBps (r6 + 1) r1 r2 r3 r4 r5 := by
    have := T17_gate_cyclic_symmetry (r6 + 1) r1 r2 r3 r4 r5
    exact this.symm
  have c4 : actionRunnerV2GateBps r1 r2 r3 r4 r5 r6 = actionRunnerV2GateBps r6 r1 r2 r3 r4 r5 := by
    have := T17_gate_cyclic_symmetry r6 r1 r2 r3 r4 r5
    exact this.symm
  rw [c1, c2, c3, c4]
  omega

end ProofGateActionRunnerV2Hardened

#print axioms ProofGateActionRunnerV2Hardened.pass_implies_bounds
#print axioms ProofGateActionRunnerV2Hardened.mul_bound_40
#print axioms ProofGateActionRunnerV2Hardened.bilinear_hessian_one
#print axioms ProofGateActionRunnerV2Hardened.T01_d1_bool_or_help_or_sysexit0_never_passes
#print axioms ProofGateActionRunnerV2Hardened.T02_d2_non_ascii_or_leading_zero_or_oob_port_rejected
#print axioms ProofGateActionRunnerV2Hardened.T03_d2_http_cli_conflict_veto
#print axioms ProofGateActionRunnerV2Hardened.T04_d3_traversal_or_unsupported_sarif_rejected
#print axioms ProofGateActionRunnerV2Hardened.T05_d4_incompatible_format_rejected
#print axioms ProofGateActionRunnerV2Hardened.T06_d5_self_alias_or_oversize_rejected
#print axioms ProofGateActionRunnerV2Hardened.T07_d6_unoptin_selftest_rejected
#print axioms ProofGateActionRunnerV2Hardened.T08_gate_min_pass_exact
#print axioms ProofGateActionRunnerV2Hardened.T09_gate_lock80_exact
#print axioms ProofGateActionRunnerV2Hardened.T10_gate_max_pass_exact
#print axioms ProofGateActionRunnerV2Hardened.T11_gate_ood_veto
#print axioms ProofGateActionRunnerV2Hardened.T12_gate_below60_veto
#print axioms ProofGateActionRunnerV2Hardened.T13_gate_pass_bounds
#print axioms ProofGateActionRunnerV2Hardened.T14_gate_noncompensatory_separation
#print axioms ProofGateActionRunnerV2Hardened.T15_gate_unit_step_r1_monotone
#print axioms ProofGateActionRunnerV2Hardened.T16_gate_hessian_edge12_exact
#print axioms ProofGateActionRunnerV2Hardened.T17_gate_cyclic_symmetry
#print axioms ProofGateActionRunnerV2Hardened.T18_gate_hessian_edge61_exact
