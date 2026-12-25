/-
SPDX-License-Identifier: MIT
Formal Soundness of Finite Orbit-Exhaustion Receipts & Trust Boundaries (Pure-Init Lean 4).

Zero external imports, zero `sorry`, zero custom axioms.
Formalizes:
  1. The O1 + O2 + DRAT/LRAT-UNSAT + O3 master soundness theorem (`orbit_exhaustion_master_closure`)
     and the intermediate orbit-completeness lemma (`orbit_exhaustion_completeness_from_unsat`).
  2. Minimal separating countermodels showing why `qed_accept_allowed` MUST remain `false`
     whenever either semantic encoding verification (O2) or domain-property verification (O3)
     is unverified (`o2_unclosed_countermodel`, `o3_unclosed_countermodel`,
     `qed_gate_soundness`, `qed_blocked_when_o2_false`, `qed_blocked_when_o3_false`).
  3. Exact-weight blocking-clause soundness: for assignments of fixed Hamming weight `k`,
     an all-negative blocking clause on `k` distinct true indices of `m` is falsified by `a`
     if and only if `a` is true on every one of those `k` indices (`k_neg_blocking_falsified_iff`).
  4. Dual cardinality decomposition (`exact_weight_iff_le_and_compl_le`) justifying the
     two-sided Sinz (2005) sequential-counter encoding (`sum(x) <= k` and `sum(not x) <= n - k`),
     together with inductive step and overflow soundness (`sinz_step_threshold_iff`,
     `sinz_overflow_clause_iff`).
  5. Lagrange orbit-stabilizer divisibility identity (`lagrange_orbit_size_exact`).
-/

set_option autoImplicit false
set_option warningAsError true

namespace ProofGate.OrbitExhaustionSoundness

/-- Receipt-level epistemic gate: QED acceptance requires all three obligations
    (O1: valid canonical orbits + verified CNF UNSAT, O2: faithful CNF semantic encoding,
    O3: domain property verified on every declared orbit). -/
def qedAcceptAllowed (o1CertVerified o2SemanticVerified o3PropertyVerified : Bool) : Bool :=
  o1CertVerified && o2SemanticVerified && o3PropertyVerified

/-- Theorem 1: If O2 (semantic encoding verification) is false, `qedAcceptAllowed` is false
    even when DRAT/LRAT UNSAT (O1) and domain bounds (O3) are verified. -/
theorem qed_blocked_when_o2_false (o1 o3 : Bool) :
    qedAcceptAllowed o1 false o3 = false := by
  cases o1 <;> cases o3 <;> rfl

#print axioms qed_blocked_when_o2_false

/-- Theorem 2: If O3 (domain property on declared orbits) is false, `qedAcceptAllowed` is false
    even when O1 and O2 are verified. -/
theorem qed_blocked_when_o3_false (o1 o2 : Bool) :
    qedAcceptAllowed o1 o2 false = false := by
  cases o1 <;> cases o2 <;> rfl

#print axioms qed_blocked_when_o3_false

/-- Theorem 3: `qedAcceptAllowed` evaluates to `true` iff all three obligations hold. -/
theorem qed_gate_soundness (o1 o2 o3 : Bool) :
    qedAcceptAllowed o1 o2 o3 = true ↔
      (o1 = true ∧ o2 = true ∧ o3 = true) := by
  cases o1 <;> cases o2 <;> cases o3 <;> simp [qedAcceptAllowed]

#print axioms qed_gate_soundness

/-- Theorem 4 (Orbit-Completeness from Forward Reduction + CNF UNSAT):
    If every valid object outside `Declared` induces a satisfying assignment of the bound CNF (O2),
    and the bound CNF has no satisfying assignment (DRAT/LRAT UNSAT), then every valid object
    belongs to `Declared` (using `Decidable (Declared x)` for constructive case split). -/
theorem orbit_exhaustion_completeness_from_unsat
    {α σ : Type}
    (ValidSpace Declared : α → Prop)
    [∀ x, Decidable (Declared x)]
    (CnfSat : σ → Prop)
    (h_o2_forward : ∀ x : α, ValidSpace x → ¬ Declared x → ∃ s : σ, CnfSat s)
    (h_cnf_unsat : ¬ ∃ s : σ, CnfSat s) :
    ∀ x : α, ValidSpace x → Declared x := by
  intro x h_valid
  by_cases h_dec : Declared x
  · exact h_dec
  · exfalso
    exact h_cnf_unsat (h_o2_forward x h_valid h_dec)

#print axioms orbit_exhaustion_completeness_from_unsat

/-- Theorem 5 (Master O1 + O2 + UNSAT + O3 Soundness Closure):
    Combining forward semantic reduction (O2), verified CNF UNSAT, and absence of bad witnesses
    across all declared orbits (O3) proves absence of bad witnesses across the entire valid space. -/
theorem orbit_exhaustion_master_closure
    {α σ : Type}
    (ValidSpace Declared Bad : α → Prop)
    [∀ x, Decidable (Declared x)]
    (CnfSat : σ → Prop)
    (h_o2_forward : ∀ x : α, ValidSpace x → ¬ Declared x → ∃ s : σ, CnfSat s)
    (h_cnf_unsat : ¬ ∃ s : σ, CnfSat s)
    (h_o3_safe : ∀ x : α, Declared x → ¬ Bad x) :
    ∀ x : α, ValidSpace x → ¬ Bad x := by
  intro x h_valid
  have h_in_decl : Declared x :=
    orbit_exhaustion_completeness_from_unsat ValidSpace Declared CnfSat h_o2_forward h_cnf_unsat x h_valid
  exact h_o3_safe x h_in_decl

#print axioms orbit_exhaustion_master_closure

/-- Theorem 6 (Minimal Separating Countermodel when O2 is omitted):
    On `Bool`, let `ValidSpace := fun _ => True`, `Declared := fun b => b = false`,
    `Bad := fun b => b = true`, and `CnfSat := fun (_ : Unit) => False` (trivially UNSAT CNF).
    Then O1 (`Declared ⊆ ValidSpace`), CNF UNSAT, and O3 (`∀ x, Declared x → ¬ Bad x`) all hold,
    yet `true` is a valid bad witness (`ValidSpace true ∧ Bad true`). -/
theorem o2_unclosed_countermodel :
    ∃ (ValidSpace Declared Bad : Bool → Prop) (CnfSat : Unit → Prop),
      (∀ x, Declared x → ValidSpace x) ∧
      (¬ ∃ s, CnfSat s) ∧
      (∀ x, Declared x → ¬ Bad x) ∧
      (∃ x, ValidSpace x ∧ Bad x) := by
  refine ⟨(fun _ => True), (fun b => b = false), (fun b => b = true), (fun _ => False), ?_, ?_, ?_, ?_⟩
  · intro _ _; trivial
  · intro ⟨_, h⟩; exact h
  · intro x hx hbad; rw [hx] at hbad; cases hbad
  · exact ⟨true, trivial, rfl⟩

#print axioms o2_unclosed_countermodel

/-- Theorem 7 (Minimal Separating Countermodel when O3 is omitted):
    Even when O1, O2, and CNF UNSAT hold (`ValidSpace` equals `Declared`), omitting O3 allows
    a declared element itself to satisfy `Bad`. -/
theorem o3_unclosed_countermodel :
    ∃ (ValidSpace Declared Bad : Bool → Prop) (CnfSat : Unit → Prop),
      (∀ x, Declared x → ValidSpace x) ∧
      (∀ x, ValidSpace x → ¬ Declared x → ∃ s, CnfSat s) ∧
      (¬ ∃ s, CnfSat s) ∧
      (∃ x, ValidSpace x ∧ Bad x) := by
  refine ⟨(fun b => b = false), (fun b => b = false), (fun b => b = false), (fun _ => False), ?_, ?_, ?_, ?_⟩
  · intro _ h; exact h
  · intro _ hv hnd; exfalso; exact hnd hv
  · intro ⟨_, h⟩; exact h
  · exact ⟨false, rfl, rfl⟩

#print axioms o3_unclosed_countermodel

/-- An all-negative blocking clause over indices `idxs` evaluates to `true` under assignment `a`
    iff at least one index `i ∈ idxs` has `a i = false`. -/
def evalAllNegClause (a : Nat → Bool) : List Nat → Bool
  | [] => false
  | i :: rest => (!a i) || evalAllNegClause a rest

/-- Predicate stating that `a` evaluates to `true` on every index in `idxs`. -/
def allIndicesTrue (a : Nat → Bool) : List Nat → Prop
  | [] => True
  | i :: rest => a i = true ∧ allIndicesTrue a rest

/-- Theorem 8 (Exact Blocking-Clause Falsification Equivalence):
    An all-negative clause `∨_{i ∈ idxs} ¬a(i)` evaluates to `false` under `a`
    if and only if `a(i) = true` for every `i ∈ idxs`. -/
theorem k_neg_blocking_falsified_iff (a : Nat → Bool) (idxs : List Nat) :
    evalAllNegClause a idxs = false ↔ allIndicesTrue a idxs := by
  induction idxs with
  | nil =>
      simp [evalAllNegClause, allIndicesTrue]
  | cons i rest ih =>
      simp only [evalAllNegClause, allIndicesTrue, Bool.or_eq_false_iff, Bool.not_eq_false']
      exact ⟨fun h => ⟨h.1, ih.mp h.2⟩, fun h => ⟨h.1, ih.mpr h.2⟩⟩

#print axioms k_neg_blocking_falsified_iff

/-- Theorem 9 (Dual Cardinality Equivalence for Sinz Exact-Weight Encoding):
    For any `w` true bits and `c` false bits summing to `n` (`w + c = n`, e.g. `n = 36, k = 18`),
    having exact weight `w = k` is equivalent to the conjunction of the two upper-bound
    inequalities `w ≤ k` and `c ≤ n - k` (provided `k ≤ n`). -/
theorem exact_weight_iff_le_and_compl_le (n k w c : Nat) (h_part : w + c = n) (h_kn : k ≤ n) :
    w = k ↔ (w ≤ k ∧ c ≤ n - k) := by
  omega

#print axioms exact_weight_iff_le_and_compl_le

/-- Exact unary counter threshold bit: `sinzUnaryBit prefixSum j` is `true` iff `j ≤ prefixSum`.
    This mirrors the Sinz sequential counter semantics `s[i][j] ↔ (prefix_sum(i) ≥ j)`. -/
def sinzUnaryBit (prefixSum j : Nat) : Bool :=
  decide (j ≤ prefixSum)

/-- Theorem 10 (Sinz Sequential-Counter Step Recurrence):
    For every threshold `j ≥ 2`, `j ≤ prevSum + (if xi then 1 else 0)` holds if and only if
    either `j ≤ prevSum` or (`xi = true` and `j - 1 ≤ prevSum`). -/
theorem sinz_step_threshold_iff (prevSum j : Nat) (xi : Bool) (hj : 2 ≤ j) :
    sinzUnaryBit (prevSum + if xi then 1 else 0) j =
      (sinzUnaryBit prevSum j || (xi && sinzUnaryBit prevSum (j - 1))) := by
  cases xi with
  | false =>
      simp only [sinzUnaryBit, Bool.false_and, Bool.or_false]
      by_cases h : j ≤ prevSum <;> simp [h]
  | true =>
      simp only [sinzUnaryBit, Bool.true_and]
      by_cases h1 : j ≤ prevSum
      · have h2 : j ≤ prevSum + 1 := by omega
        simp [h1, h2]
      · by_cases h3 : j - 1 ≤ prevSum
        · have h2 : j ≤ prevSum + 1 := by omega
          simp [h1, h2, h3]
        · have h2 : ¬ (j ≤ prevSum + 1) := by omega
          simp [h1, h2, h3]

#print axioms sinz_step_threshold_iff

/-- Theorem 11 (Sinz Overflow Clause Soundness):
    At threshold `k`, the overflow clause `¬(xi = true ∧ k ≤ prevSum)` holds if and only if
    `prevSum + (if xi then 1 else 0) ≤ k`, provided the prefix invariant `prevSum ≤ k` holds. -/
theorem sinz_overflow_clause_iff (prevSum k : Nat) (xi : Bool) (h_prev : prevSum ≤ k) :
    (!(xi && sinzUnaryBit prevSum k) = true) ↔
      prevSum + (if xi then 1 else 0) ≤ k := by
  cases xi with
  | false =>
      simp [h_prev]
  | true =>
      by_cases hk : k ≤ prevSum
      · have hnot : ¬ (prevSum + 1 ≤ k) := by omega
        simp [sinzUnaryBit, hk, hnot]
      · have hle : prevSum + 1 ≤ k := by omega
        simp [sinzUnaryBit, hk, hle]

#print axioms sinz_overflow_clause_iff

/-- Theorem 12 (Lagrange Orbit-Stabilizer Divisibility Guard):
    Whenever `1 ≤ stab` and `groupOrder % stab = 0`, the orbit size `groupOrder / stab`
    is strictly positive and satisfies `(groupOrder / stab) * stab = groupOrder`. -/
theorem lagrange_orbit_size_exact (groupOrder stab : Nat)
    (h_go : 1 ≤ groupOrder) (_h_stab : 1 ≤ stab) (h_div : groupOrder % stab = 0) :
    1 ≤ groupOrder / stab ∧ (groupOrder / stab) * stab = groupOrder := by
  have h_eq : (groupOrder / stab) * stab = groupOrder := by
    have h1 := Nat.div_add_mod groupOrder stab
    rw [h_div, Nat.add_zero, Nat.mul_comm] at h1
    exact h1
  have h_pos : 1 ≤ groupOrder / stab := by
    match hq : groupOrder / stab with
    | 0 =>
        rw [hq, Nat.zero_mul] at h_eq
        omega
    | n + 1 =>
        omega
  exact ⟨h_pos, h_eq⟩

#print axioms lagrange_orbit_size_exact

end ProofGate.OrbitExhaustionSoundness
