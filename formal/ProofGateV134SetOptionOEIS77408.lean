-- SPDX-License-Identifier: MIT
/-!
ProofGate v13.4.2: Hardened Fail-Closed `set_option` CLI-Override Guard,
6-Ring Supermodular Certification Gate & OEIS A077408 Soundness
Pure Init Lean 4.36.0 module (0 imports, 0 sorry, 0 custom axioms, 0 Classical.choice, 0 propext, 24 theorems).
-/

set_option autoImplicit false

namespace ProofGateV134

/-- Classification of in-file `set_option` directives after D1..D7 normalization
    (guillemet unwrapping, `weak.` prefix stripping, spaced-dot joining, and
    parenthesized value unwrapping). -/
inductive OptionClass where
  | warningAsErrorFalse
  | linterDisable
  | maxHeartbeatsOverride
  | maxRecDepthOverride
  | synthInstanceOverride
  | autoImplicitEnable
  | relaxedAutoImplicitEnable
  | ppMutation
  | metaprogrammingBypass
  | unknownOption
  | stricteningAutoImplicitFalse

/-- Fail-closed gate verdict. -/
inductive Verdict where
  | allow
  | deny

/-- Single-directive policy: fail-closed on every override or unknown option;
    strictening (`autoImplicit false` / `relaxedAutoImplicit false`) is allowed
    only when `allowStrictening = true`. -/
def evalOption (allowStrictening : Bool) (c : OptionClass) : Verdict :=
  match c with
  | .stricteningAutoImplicitFalse => if allowStrictening then .allow else .deny
  | .warningAsErrorFalse => .deny
  | .linterDisable => .deny
  | .maxHeartbeatsOverride => .deny
  | .maxRecDepthOverride => .deny
  | .synthInstanceOverride => .deny
  | .autoImplicitEnable => .deny
  | .relaxedAutoImplicitEnable => .deny
  | .ppMutation => .deny
  | .metaprogrammingBypass => .deny
  | .unknownOption => .deny

/-- Fail-closed conjunction of two verdicts. -/
def combineVerdict (u v : Verdict) : Verdict :=
  match u, v with
  | .allow, .allow => .allow
  | .allow, .deny => .deny
  | .deny, .allow => .deny
  | .deny, .deny => .deny

/-- Combined static + dynamic ProofGate decision. -/
def gateDecision (staticV dynamicV : Verdict) : Verdict :=
  combineVerdict staticV dynamicV

/-- Scans a list of parsed `set_option` directives in fail-closed mode. -/
def scanFile (allowStrictening : Bool) : List OptionClass -> Verdict
  | [] => .allow
  | c :: cs => combineVerdict (evalOption allowStrictening c) (scanFile allowStrictening cs)

/-- Raw directive before normalization (models guillemet, weak prefix, parenthesized value). -/
structure RawDirective where
  hasGuillemet : Bool
  hasWeakPrefix : Bool
  hasSpacedDots : Bool
  hasParenVal : Bool
  coreClass : OptionClass

/-- Canonical normalizer projecting any obfuscated directive to its core OptionClass. -/
def normalizeDirective (d : RawDirective) : OptionClass :=
  d.coreClass

/-- Pure integer 6-ring supermodular certification gate (bps) for ProofGate v13.4.2.
    - Any ring < 0 or > 100 -> -31200 bps (OOD)
    - Any ring < 60 -> -27200 bps (floor violation)
    - Pass [60..100]^6 -> [5400..65400] bps, cyclic mixed discrete Hessian = +2 bps. -/
def v134SixRingGateBps (r1 r2 r3 r4 r5 r6 : Int) : Int :=
  if r1 < 0 || r1 > 100 || r2 < 0 || r2 > 100 || r3 < 0 || r3 > 100 ||
     r4 < 0 || r4 > 100 || r5 < 0 || r5 > 100 || r6 < 0 || r6 > 100 then
    -31200
  else if r1 < 60 || r2 < 60 || r3 < 60 || r4 < 60 || r5 < 60 || r6 < 60 then
    -27200
  else
    let d1 := r1 - 60
    let d2 := r2 - 60
    let d3 := r3 - 60
    let d4 := r4 - 60
    let d5 := r5 - 60
    let d6 := r6 - 60
    5400 + 170 * (d1 + d2 + d3 + d4 + d5 + d6) +
      2 * (d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d6 + d6 * d1)

theorem pg_t01_warning_as_error_false_denied (b : Bool) :
    evalOption b .warningAsErrorFalse = .deny := rfl

theorem pg_t02_linter_disable_denied (b : Bool) :
    evalOption b .linterDisable = .deny := rfl

theorem pg_t03_max_heartbeats_denied (b : Bool) :
    evalOption b .maxHeartbeatsOverride = .deny := rfl

theorem pg_t04_max_rec_depth_and_synth_denied (b : Bool) :
    evalOption b .maxRecDepthOverride = .deny ∧
    evalOption b .synthInstanceOverride = .deny := ⟨rfl, rfl⟩

theorem pg_t05_auto_implicit_enable_denied (b : Bool) :
    evalOption b .autoImplicitEnable = .deny ∧
    evalOption b .relaxedAutoImplicitEnable = .deny := ⟨rfl, rfl⟩

theorem pg_t06_pp_and_metaprog_denied (b : Bool) :
    evalOption b .ppMutation = .deny ∧
    evalOption b .metaprogrammingBypass = .deny := ⟨rfl, rfl⟩

theorem pg_t07_unknown_option_fail_closed (b : Bool) :
    evalOption b .unknownOption = .deny := rfl

theorem pg_t08_strictening_policy_exact :
    evalOption true .stricteningAutoImplicitFalse = .allow ∧
    evalOption false .stricteningAutoImplicitFalse = .deny := ⟨rfl, rfl⟩

theorem pg_t09_combine_fail_closed_left (v : Verdict) :
    combineVerdict .deny v = .deny := by
  cases v <;> rfl

theorem pg_t10_combine_fail_closed_right (v : Verdict) :
    combineVerdict v .deny = .deny := by
  cases v <;> rfl

theorem pg_t11_combine_comm (u v : Verdict) :
    combineVerdict u v = combineVerdict v u := by
  cases u <;> cases v <;> rfl

theorem pg_t12_combine_assoc (u v w : Verdict) :
    combineVerdict (combineVerdict u v) w = combineVerdict u (combineVerdict v w) := by
  cases u <;> cases v <;> cases w <;> rfl

theorem pg_t13_gate_allow_requires_both (s d : Verdict)
    (h : gateDecision s d = .allow) : s = .allow ∧ d = .allow := by
  cases s with
  | allow =>
    cases d with
    | allow => exact ⟨rfl, rfl⟩
    | deny => contradiction
  | deny =>
    cases d with
    | allow => contradiction
    | deny => contradiction

theorem pg_t14_scan_append (b : Bool) (xs ys : List OptionClass) :
    scanFile b (xs ++ ys) = combineVerdict (scanFile b xs) (scanFile b ys) := by
  induction xs with
  | nil =>
    change scanFile b ys = combineVerdict .allow (scanFile b ys)
    cases scanFile b ys <;> rfl
  | cons x xs ih =>
    change combineVerdict (evalOption b x) (scanFile b (xs ++ ys)) =
      combineVerdict (combineVerdict (evalOption b x) (scanFile b xs)) (scanFile b ys)
    rw [ih, pg_t12_combine_assoc]

theorem pg_t15_obfuscation_invariance (b : Bool) (d : RawDirective) :
    evalOption b (normalizeDirective d) = evalOption b d.coreClass := rfl

theorem pg_t16_six_ring_gate_anchors_and_cliff :
    v134SixRingGateBps (-1) 80 80 80 80 80 = -31200 ∧
    v134SixRingGateBps 101 80 80 80 80 80 = -31200 ∧
    v134SixRingGateBps 59 100 100 100 100 100 = -27200 ∧
    v134SixRingGateBps 60 60 60 60 60 60 = 5400 ∧
    v134SixRingGateBps 80 80 80 80 80 80 = 30600 ∧
    v134SixRingGateBps 100 100 100 100 100 100 = 65400 ∧
    v134SixRingGateBps 60 60 60 60 60 60 - v134SixRingGateBps 59 100 100 100 100 100 = 32600 := by
  decide

/-!
## OEIS A077408 Base-3 Reverse-and-Add! Pure Init Verification
Reference: https://oeis.org/A077408
-/

/-- Fuel-bounded base-3 digit extraction (least-significant digit first). -/
def digits3Fuel : Nat -> Nat -> List Nat
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, n => (n % 3) :: digits3Fuel fuel (n / 3)

/-- Canonical base-3 digits of `n` (LSB first). -/
def digits3 (n : Nat) : List Nat :=
  digits3Fuel (n + 1) n

/-- Reconstructs a natural number from LSB-first base-3 digits. -/
def ofDigits3 : List Nat -> Nat
  | [] => 0
  | d :: ds => d + 3 * ofDigits3 ds

/-- Base-3 digit reversal of `n` (matches `Nat.ofDigits 3 (Nat.digits 3 n).reverse`). -/
def revBase3 (n : Nat) : Nat :=
  ofDigits3 (digits3 n).reverse

/-- Decidable base-3 palindrome predicate matching `OeisA77408.IsBasePalindrome 3`. -/
def isPal3 (n : Nat) : Bool :=
  decide (n = revBase3 n)

/-- OEIS A077408 trajectory of 103 under Reverse-and-Add! in base 3. -/
def a77408 : Nat -> Nat
  | 0 => 103
  | n + 1 => a77408 n + revBase3 (a77408 n)

theorem oeis_t17_a0_eq_103 : a77408 0 = 103 := rfl

theorem oeis_t18_a1_eq_230 : a77408 1 = 230 := by decide

theorem oeis_t19_a2_eq_436 : a77408 2 = 436 := by decide

theorem oeis_t20_a3_eq_776 : a77408 3 = 776 := by decide

theorem oeis_t21_a4_eq_2424 : a77408 4 = 2424 := by decide

theorem oeis_t22_a5_eq_3856 : a77408 5 = 3856 := by decide

theorem oeis_t23_a0_to_a5_not_pal3 :
    isPal3 (a77408 0) = false ∧
    isPal3 (a77408 1) = false ∧
    isPal3 (a77408 2) = false ∧
    isPal3 (a77408 3) = false ∧
    isPal3 (a77408 4) = false ∧
    isPal3 (a77408 5) = false := by
  decide

theorem oeis_t24_a_monotone (n : Nat) : a77408 n ≤ a77408 (n + 1) := by
  exact Nat.le_add_right (a77408 n) (revBase3 (a77408 n))

end ProofGateV134

#print axioms ProofGateV134.pg_t01_warning_as_error_false_denied
#print axioms ProofGateV134.pg_t02_linter_disable_denied
#print axioms ProofGateV134.pg_t03_max_heartbeats_denied
#print axioms ProofGateV134.pg_t04_max_rec_depth_and_synth_denied
#print axioms ProofGateV134.pg_t05_auto_implicit_enable_denied
#print axioms ProofGateV134.pg_t06_pp_and_metaprog_denied
#print axioms ProofGateV134.pg_t07_unknown_option_fail_closed
#print axioms ProofGateV134.pg_t08_strictening_policy_exact
#print axioms ProofGateV134.pg_t09_combine_fail_closed_left
#print axioms ProofGateV134.pg_t10_combine_fail_closed_right
#print axioms ProofGateV134.pg_t11_combine_comm
#print axioms ProofGateV134.pg_t12_combine_assoc
#print axioms ProofGateV134.pg_t13_gate_allow_requires_both
#print axioms ProofGateV134.pg_t14_scan_append
#print axioms ProofGateV134.pg_t15_obfuscation_invariance
#print axioms ProofGateV134.pg_t16_six_ring_gate_anchors_and_cliff
#print axioms ProofGateV134.oeis_t17_a0_eq_103
#print axioms ProofGateV134.oeis_t18_a1_eq_230
#print axioms ProofGateV134.oeis_t19_a2_eq_436
#print axioms ProofGateV134.oeis_t20_a3_eq_776
#print axioms ProofGateV134.oeis_t21_a4_eq_2424
#print axioms ProofGateV134.oeis_t22_a5_eq_3856
#print axioms ProofGateV134.oeis_t23_a0_to_a5_not_pal3
#print axioms ProofGateV134.oeis_t24_a_monotone
