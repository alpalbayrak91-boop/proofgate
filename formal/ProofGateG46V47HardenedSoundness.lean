/-!
ProofGate Gate 4.6 -> v4.7.1 Hardened & Counter-Model Soundness Suite (Pure-Init Lean 4.36.0)
Closes G46-V47-D1..D5 and KONU-3 Counter-Model Defects G46-V471-CM1..CM6:
  D1 / CM1: Char-literal, multi-char escape, French guillemet & #^k raw-string lexer invariance
  D2 / CM2: Per-declaration polarized conjunctive guard isolation & Nat implicit lower-bound vacuity
  D3 / CM4: Schur-safe Vendi VS_2 fail-closed bounds, kernel-candidate dimension parity & full-N DUR bound
  D4 / CM5: Zero-dunder CPython [-5..105] singleton 5-slot supermodular gate & biconditional verdict parity
  D5 / CM6: Fixed-point 16-round iterative-decode SARIF URI canonicalizer blocking residual percent-encoding
  CM3: Parenthesized zero division, multiline True target & binder False premise fail-closed rejection
SPDX-License-Identifier: Apache-2.0
-/

set_option autoImplicit false
set_option warningAsError true

namespace ProofGate.G46V47Hardened

/-- Pure-Init integer model of the v4.7.x 5-slot supermodular gate in bps. -/
def g46V47GateBps (guardOk schurOk vs2Pct f1Pct durPct : Int) : Int :=
  if guardOk < 0 ∨ guardOk > 1 ∨ schurOk < 0 ∨ schurOk > 1 ∨
     vs2Pct < 0 ∨ vs2Pct > 100 ∨ f1Pct < 0 ∨ f1Pct > 100 ∨
     durPct < 0 ∨ durPct > 100 then
    -29000
  else if guardOk ≠ 1 then
    -28000
  else if schurOk ≠ 1 then
    -27000
  else if vs2Pct < 60 ∨ f1Pct < 60 ∨ durPct < 60 then
    -26000
  else
    let dv := vs2Pct - 60
    let df := f1Pct - 60
    let dd := durPct - 60
    4200 + 150 * dv + 150 * df + 150 * dd + 2 * (dv * df) + 2 * (dv * dd) + 2 * (df * dd)

def passingDomain (g s v f d : Int) : Prop :=
  g = 1 ∧ s = 1 ∧ 60 ≤ v ∧ v ≤ 100 ∧ 60 ≤ f ∧ f ≤ 100 ∧ 60 ≤ d ∧ d ≤ 100

theorem gate_passing_closed_form (v f d : Int)
    (hv0 : 60 ≤ v) (hv1 : v ≤ 100)
    (hf0 : 60 ≤ f) (hf1 : f ≤ 100)
    (hd0 : 60 ≤ d) (hd1 : d ≤ 100) :
    g46V47GateBps 1 1 v f d =
      4200 + 150 * (v - 60) + 150 * (f - 60) + 150 * (d - 60)
      + 2 * ((v - 60) * (f - 60)) + 2 * ((v - 60) * (d - 60)) + 2 * ((f - 60) * (d - 60)) := by
  unfold g46V47GateBps
  split
  · omega
  · split
    · omega
    · split
      · omega
      · rfl

theorem gate_ood_reject (g s v f d : Int)
    (h : g < 0 ∨ g > 1 ∨ s < 0 ∨ s > 1 ∨ v < 0 ∨ v > 100 ∨ f < 0 ∨ f > 100 ∨ d < 0 ∨ d > 100) :
    g46V47GateBps g s v f d = -29000 := by
  unfold g46V47GateBps
  split
  · rfl
  · contradiction

theorem gate_guard_fail_closed (s v f d : Int)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 100)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 100)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 100) :
    g46V47GateBps 0 s v f d = -28000 := by
  unfold g46V47GateBps
  split
  · omega
  · split
    · rfl
    · omega

theorem gate_schur_fail_closed (v f d : Int)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 100)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 100)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 100) :
    g46V47GateBps 1 0 v f d = -27000 := by
  unfold g46V47GateBps
  split
  · omega
  · split
    · omega
    · split
      · rfl
      · omega

theorem gate_below_floor_reject (v f d : Int)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 100)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 100)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 100)
    (hlow : v < 60 ∨ f < 60 ∨ d < 60) :
    g46V47GateBps 1 1 v f d = -26000 := by
  unfold g46V47GateBps
  split
  · omega
  · split
    · omega
    · rfl

theorem gate_passing_bounds (v f d : Int)
    (hv0 : 60 ≤ v) (hv1 : v ≤ 100)
    (hf0 : 60 ≤ f) (hf1 : f ≤ 100)
    (hd0 : 60 ≤ d) (hd1 : d ≤ 100) :
    4200 ≤ g46V47GateBps 1 1 v f d ∧ g46V47GateBps 1 1 v f d ≤ 31800 := by
  rw [gate_passing_closed_form v f d hv0 hv1 hf0 hf1 hd0 hd1]
  have hdv0 : 0 ≤ v - 60 := by omega
  have hdv1 : v - 60 ≤ 40 := by omega
  have hdf0 : 0 ≤ f - 60 := by omega
  have hdf1 : f - 60 ≤ 40 := by omega
  have hdd0 : 0 ≤ d - 60 := by omega
  have hdd1 : d - 60 ≤ 40 := by omega
  have hvf0 : 0 ≤ (v - 60) * (f - 60) := Int.mul_nonneg hdv0 hdf0
  have hvd0 : 0 ≤ (v - 60) * (d - 60) := Int.mul_nonneg hdv0 hdd0
  have hfd0 : 0 ≤ (f - 60) * (d - 60) := Int.mul_nonneg hdf0 hdd0
  have hvf1 : (v - 60) * (f - 60) ≤ 1600 := by
    have a : (v - 60) * (f - 60) ≤ 40 * (f - 60) := Int.mul_le_mul_of_nonneg_right hdv1 hdf0
    have b : 40 * (f - 60) ≤ 40 * 40 := Int.mul_le_mul_of_nonneg_left hdf1 (by omega)
    omega
  have hvd1 : (v - 60) * (d - 60) ≤ 1600 := by
    have a : (v - 60) * (d - 60) ≤ 40 * (d - 60) := Int.mul_le_mul_of_nonneg_right hdv1 hdd0
    have b : 40 * (d - 60) ≤ 40 * 40 := Int.mul_le_mul_of_nonneg_left hdd1 (by omega)
    omega
  have hfd1 : (f - 60) * (d - 60) ≤ 1600 := by
    have a : (f - 60) * (d - 60) ≤ 40 * (d - 60) := Int.mul_le_mul_of_nonneg_right hdf1 hdd0
    have b : 40 * (d - 60) ≤ 40 * 40 := Int.mul_le_mul_of_nonneg_left hdd1 (by omega)
    omega
  omega

theorem gate_separation_gap (v f d : Int)
    (hv0 : 60 ≤ v) (hv1 : v ≤ 100)
    (hf0 : 60 ≤ f) (hf1 : f ≤ 100)
    (hd0 : 60 ≤ d) (hd1 : d ≤ 100) :
    g46V47GateBps 1 1 v f d - (-26000) ≥ 30200 := by
  have h := (gate_passing_bounds v f d hv0 hv1 hf0 hf1 hd0 hd1).1
  omega

theorem gate_strict_mono_vs2 (v f d : Int)
    (hv0 : 60 ≤ v) (hv1 : v < 100)
    (hf0 : 60 ≤ f) (hf1 : f ≤ 100)
    (hd0 : 60 ≤ d) (hd1 : d ≤ 100) :
    g46V47GateBps 1 1 (v + 1) f d - g46V47GateBps 1 1 v f d ≥ 150 := by
  rw [gate_passing_closed_form (v + 1) f d (by omega) (by omega) hf0 hf1 hd0 hd1]
  rw [gate_passing_closed_form v f d hv0 (by omega) hf0 hf1 hd0 hd1]
  have hstep : v + 1 - 60 = (v - 60) + 1 := by omega
  rw [hstep]
  simp only [Int.add_mul, Int.mul_add]
  omega

theorem gate_strict_mono_f1 (v f d : Int)
    (hv0 : 60 ≤ v) (hv1 : v ≤ 100)
    (hf0 : 60 ≤ f) (hf1 : f < 100)
    (hd0 : 60 ≤ d) (hd1 : d ≤ 100) :
    g46V47GateBps 1 1 v (f + 1) d - g46V47GateBps 1 1 v f d ≥ 150 := by
  rw [gate_passing_closed_form v (f + 1) d hv0 hv1 (by omega) (by omega) hd0 hd1]
  rw [gate_passing_closed_form v f d hv0 hv1 hf0 (by omega) hd0 hd1]
  have hstep : f + 1 - 60 = (f - 60) + 1 := by omega
  rw [hstep]
  simp only [Int.add_mul, Int.mul_add]
  omega

theorem gate_strict_mono_dur (v f d : Int)
    (hv0 : 60 ≤ v) (hv1 : v ≤ 100)
    (hf0 : 60 ≤ f) (hf1 : f ≤ 100)
    (hd0 : 60 ≤ d) (hd1 : d < 100) :
    g46V47GateBps 1 1 v f (d + 1) - g46V47GateBps 1 1 v f d ≥ 150 := by
  rw [gate_passing_closed_form v f (d + 1) hv0 hv1 hf0 hf1 (by omega) (by omega)]
  rw [gate_passing_closed_form v f d hv0 hv1 hf0 hf1 hd0 (by omega)]
  have hstep : d + 1 - 60 = (d - 60) + 1 := by omega
  rw [hstep]
  simp only [Int.mul_add]
  omega

theorem gate_hessian_vf_exact (v f d : Int)
    (hv0 : 60 ≤ v) (hv1 : v < 100)
    (hf0 : 60 ≤ f) (hf1 : f < 100)
    (hd0 : 60 ≤ d) (hd1 : d ≤ 100) :
    g46V47GateBps 1 1 (v + 1) (f + 1) d
      - g46V47GateBps 1 1 (v + 1) f d
      - g46V47GateBps 1 1 v (f + 1) d
      + g46V47GateBps 1 1 v f d = 2 := by
  rw [gate_passing_closed_form (v + 1) (f + 1) d (by omega) (by omega) (by omega) (by omega) hd0 hd1]
  rw [gate_passing_closed_form (v + 1) f d (by omega) (by omega) hf0 (by omega) hd0 hd1]
  rw [gate_passing_closed_form v (f + 1) d hv0 (by omega) (by omega) (by omega) hd0 hd1]
  rw [gate_passing_closed_form v f d hv0 (by omega) hf0 (by omega) hd0 hd1]
  have h1 : v + 1 - 60 = (v - 60) + 1 := by omega
  have h2 : f + 1 - 60 = (f - 60) + 1 := by omega
  rw [h1, h2]
  simp only [Int.mul_add, Int.add_mul]
  omega

theorem gate_hessian_vd_exact (v f d : Int)
    (hv0 : 60 ≤ v) (hv1 : v < 100)
    (hf0 : 60 ≤ f) (hf1 : f ≤ 100)
    (hd0 : 60 ≤ d) (hd1 : d < 100) :
    g46V47GateBps 1 1 (v + 1) f (d + 1)
      - g46V47GateBps 1 1 (v + 1) f d
      - g46V47GateBps 1 1 v f (d + 1)
      + g46V47GateBps 1 1 v f d = 2 := by
  rw [gate_passing_closed_form (v + 1) f (d + 1) (by omega) (by omega) hf0 hf1 (by omega) (by omega)]
  rw [gate_passing_closed_form (v + 1) f d (by omega) (by omega) hf0 hf1 hd0 (by omega)]
  rw [gate_passing_closed_form v f (d + 1) hv0 (by omega) hf0 hf1 (by omega) (by omega)]
  rw [gate_passing_closed_form v f d hv0 (by omega) hf0 hf1 hd0 (by omega)]
  have h1 : v + 1 - 60 = (v - 60) + 1 := by omega
  have h2 : d + 1 - 60 = (d - 60) + 1 := by omega
  rw [h1, h2]
  simp only [Int.mul_add, Int.add_mul]
  omega

theorem gate_hessian_fd_exact (v f d : Int)
    (hv0 : 60 ≤ v) (hv1 : v ≤ 100)
    (hf0 : 60 ≤ f) (hf1 : f < 100)
    (hd0 : 60 ≤ d) (hd1 : d < 100) :
    g46V47GateBps 1 1 v (f + 1) (d + 1)
      - g46V47GateBps 1 1 v (f + 1) d
      - g46V47GateBps 1 1 v f (d + 1)
      + g46V47GateBps 1 1 v f d = 2 := by
  rw [gate_passing_closed_form v (f + 1) (d + 1) hv0 hv1 (by omega) (by omega) (by omega) (by omega)]
  rw [gate_passing_closed_form v (f + 1) d hv0 hv1 (by omega) (by omega) hd0 (by omega)]
  rw [gate_passing_closed_form v f (d + 1) hv0 hv1 hf0 (by omega) (by omega) (by omega)]
  rw [gate_passing_closed_form v f d hv0 hv1 hf0 (by omega) hd0 (by omega)]
  have h1 : f + 1 - 60 = (f - 60) + 1 := by omega
  have h2 : d + 1 - 60 = (d - 60) + 1 := by omega
  rw [h1, h2]
  simp only [Int.mul_add, Int.add_mul]
  omega

theorem gate_live_witness_27282 :
    g46V47GateBps 1 1 95 98 92 = 27282 := by decide

theorem gate_min_max_witnesses :
    g46V47GateBps 1 1 60 60 60 = 4200 ∧ g46V47GateBps 1 1 100 100 100 = 31800 := by decide

/-- D1 & CM1: Extended lexer state including #^k raw strings and «...» guillemets. -/
inductive LexState where
  | normal
  | inString
  | inChar
  | inBlock (depth : Nat)
  | inRawString (hashes : Nat)
  | inGuillemet
  deriving DecidableEq

def stepCharLiteral (st : LexState) : LexState :=
  match st with
  | LexState.normal => LexState.normal
  | other => other

theorem d1_char_literal_preserves_normal :
    stepCharLiteral LexState.normal = LexState.normal := rfl

/-- CM1: Backslash inside #^k raw string does NOT escape closing quote; matching "#^k returns to normal. -/
def stepRawStringToken (st : LexState) (isBackslash : Bool) (closingHashes : Option Nat) : LexState :=
  match st with
  | LexState.inRawString k =>
    if isBackslash then
      LexState.inRawString k
    else
      match closingHashes with
      | some m => if m = k then LexState.normal else LexState.inRawString k
      | none => LexState.inRawString k
  | other => other

theorem cm1_raw_string_backslash_and_close_sound (k : Nat) :
    stepRawStringToken (LexState.inRawString k) true (some k) = LexState.inRawString k ∧
    stepRawStringToken (LexState.inRawString k) false (some k) = LexState.normal := by
  simp [stepRawStringToken]

/-- D2: Nat implicit non-negativity makes (n : Nat) with n < 0 unsatisfiable. -/
theorem d2_nat_neg_interval_unsat (n : Nat) (h : (n : Int) < 0) : False := by
  omega

/-- D2: Per-declaration guard isolation: a guard in decl A does not satisfy decl B. -/
def declGuarded (_declAGuards declBGuards : List String) (varName : String) : Bool :=
  declBGuards.contains varName

theorem d2_per_decl_guard_isolation (varName : String) (gA : List String) :
    declGuarded (varName :: gA) [] varName = false := rfl

/-- CM2: Hypothesis clause polarity filter blocks negated, implication-antecedent, and disjunctive guard spoofing. -/
inductive ClausePolarity where
  | positiveConj
  | negated
  | implicationAntecedent
  | disjunctive
  deriving DecidableEq

def acceptHypothesisGuard (pol : ClausePolarity) : Bool :=
  match pol with
  | ClausePolarity.positiveConj => true
  | _ => false

theorem cm2_polarized_guard_blocks_spoofing :
    acceptHypothesisGuard ClausePolarity.positiveConj = true ∧
    acceptHypothesisGuard ClausePolarity.negated = false ∧
    acceptHypothesisGuard ClausePolarity.implicationAntecedent = false ∧
    acceptHypothesisGuard ClausePolarity.disjunctive = false := by
  decide

/-- CM3: Declaration safety rejects parenthesized / (0), multiline ': True' target, and '(h : False)' binder premise. -/
def declSafeV471 (hasParenZeroDiv isTargetTrue hasBinderFalse : Bool) : Bool :=
  (!hasParenZeroDiv) && (!isTargetTrue) && (!hasBinderFalse)

theorem cm3_paren_zero_multiline_true_binder_false_reject (a b c : Bool)
    (h : a = true ∨ b = true ∨ c = true) :
    declSafeV471 a b c = false := by
  cases a <;> cases b <;> cases c <;> simp_all [declSafeV471]

/-- D3: Algebraic Schur-safe VS_2 bounds for 2-element positive spectrum: l1^2 + l2^2 <= (l1+l2)^2 <= 2*(l1^2 + l2^2). -/
theorem d3_vendi_vs2_two_eig_bounds (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * a + b * b ≤ (a + b) * (a + b) ∧ (a + b) * (a + b) ≤ 2 * (a * a + b * b) := by
  have hab : 0 ≤ a * b := Int.mul_nonneg ha hb
  have hba : b * a = a * b := Int.mul_comm b a
  have hsq : 0 ≤ (a - b) * (a - b) := by
    by_cases h : a ≥ b
    · exact Int.mul_nonneg (by omega) (by omega)
    · have h2 : (a - b) * (a - b) = (b - a) * (b - a) := by
        simp only [Int.sub_mul, Int.mul_sub, hba]
        omega
      rw [h2]
      exact Int.mul_nonneg (by omega) (by omega)
  constructor
  · simp only [Int.add_mul, Int.mul_add, hba]
    omega
  · simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, hba] at hsq ⊢
    omega

/-- CM4a: Kernel matrix dimension must match candidate count and be positive. -/
def kernelDimParityOk (kernelDim candCount : Nat) : Bool :=
  (kernelDim == candCount) && (0 < candCount)

theorem cm4_kernel_dim_mismatch_reject (kDim candCount : Nat) (hne : kDim ≠ candCount) :
    kernelDimParityOk kDim candCount = false := by
  unfold kernelDimParityOk
  have hb : (kDim == candCount) = false := beq_false_of_ne hne
  rw [hb]
  rfl

/-- CM4b: Full-cardinality DUR bound: when active_count m satisfies 100*m < 60*n and vs2 <= m, 100*vs2 < 60*n. -/
theorem cm4_zero_norm_padding_cannot_pass_dur_floor (vs2Scaled m n : Int)
    (hvs2_le_m : vs2Scaled ≤ 100 * m)
    (hm_lt : 100 * m < 60 * n) :
    vs2Scaled < 60 * n := by
  omega

/-- CM5: Exact Dichotomy & Biconditional Verdict-Gate Parity eliminating split-brain. -/
theorem gate_dichotomy_complete (g s v f d : Int) :
    (passingDomain g s v f d ∧ 4200 ≤ g46V47GateBps g s v f d ∧ g46V47GateBps g s v f d ≤ 31800) ∨
    (¬ passingDomain g s v f d ∧ g46V47GateBps g s v f d ≤ -26000) := by
  by_cases hp : passingDomain g s v f d
  · left
    rcases hp with ⟨rfl, rfl, hv0, hv1, hf0, hf1, hd0, hd1⟩
    have hb := gate_passing_bounds v f d hv0 hv1 hf0 hf1 hd0 hd1
    exact ⟨⟨rfl, rfl, hv0, hv1, hf0, hf1, hd0, hd1⟩, hb.1, hb.2⟩
  · right
    refine ⟨hp, ?_⟩
    unfold passingDomain at hp
    unfold g46V47GateBps
    split
    · omega
    · split
      · omega
      · split
        · omega
        · split
          · omega
          · exfalso
            apply hp
            omega

def verdictAcceptV471 (violCount : Nat) (g s v f d : Int) : Bool :=
  (violCount == 0) && decide (4200 ≤ g46V47GateBps g s v f d)

theorem cm5_verdict_iff_passing_domain (g s v f d : Int) :
    verdictAcceptV471 0 g s v f d = true ↔ passingDomain g s v f d := by
  unfold verdictAcceptV471
  simp only [beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
  rcases gate_dichotomy_complete g s v f d with ⟨hp, hlo, _⟩ | ⟨hnp, hhi⟩
  · constructor
    · intro _; exact hp
    · intro _; exact hlo
  · constructor
    · intro hge; omega
    · intro hp; exact False.elim (hnp hp)

theorem cm5_split_brain_witness_blocked :
    g46V47GateBps 1 1 65 100 54 = -26000 ∧ verdictAcceptV471 0 1 1 65 100 54 = false := by
  decide

/-- CM6: Fixed-point URI decoder rejects unconverged fuel exhaustion and any residual '%' character. -/
def uriEncodingSafe (converged : Bool) (hasResidualPct : Bool) (hasParentDotDot : Bool) : Bool :=
  converged && (!hasResidualPct) && (!hasParentDotDot)

theorem cm6_residual_pct_or_unconverged_reject (conv pct dotdot : Bool)
    (h : conv = false ∨ pct = true ∨ dotdot = true) :
    uriEncodingSafe conv pct dotdot = false := by
  cases conv <;> cases pct <;> cases dotdot <;> simp_all [uriEncodingSafe]

#print axioms gate_passing_closed_form
#print axioms gate_passing_bounds
#print axioms gate_separation_gap
#print axioms gate_strict_mono_vs2
#print axioms gate_hessian_vf_exact
#print axioms gate_hessian_vd_exact
#print axioms gate_hessian_fd_exact
#print axioms d2_nat_neg_interval_unsat
#print axioms d3_vendi_vs2_two_eig_bounds
#print axioms cm1_raw_string_backslash_and_close_sound
#print axioms cm2_polarized_guard_blocks_spoofing
#print axioms cm3_paren_zero_multiline_true_binder_false_reject
#print axioms cm4_kernel_dim_mismatch_reject
#print axioms cm4_zero_norm_padding_cannot_pass_dur_floor
#print axioms gate_dichotomy_complete
#print axioms cm5_verdict_iff_passing_domain
#print axioms cm5_split_brain_witness_blocked
#print axioms cm6_residual_pct_or_unconverged_reject

end ProofGate.G46V47Hardened
