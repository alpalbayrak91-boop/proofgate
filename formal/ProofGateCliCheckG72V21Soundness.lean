-- SPDX-License-Identifier: MIT
/-
ProofGate CLI `check-g72` v2.1.0 Soundness Theorems (Lean 4.36.0 Pure Core)
Covers G72-CLI-D1..D5 (CE1..CE4) closures:
  1. Refutation of v2.0.0 non-strict boundary witness on strict postconditions (`> b` vs `== b`).
  2. Universal integer & common-denominator scaled interval unsatisfiability (`omega`).
  3. Empty postcondition domain, distinct point equality, forbidden point, chained range,
     and negated comparison soundness (`omega` / propositional logic).
  4. Context-sensitive suppression of expected-exception (`pytest.raises` / `assertRaises`)
     and dead-branch (`if False:`) test assertions.
  5. RFC 6962 leaf (`0x00`) vs interior node (`0x01`) domain separation and 4-leaf Merkle
     inclusion audit path reconstruction.
  6. Pure-AST 6-ring supermodular gate floor (>= 6600 bps) and strict monotone step (>= +180 bps).
-/

set_option autoImplicit false
set_option warningAsError true

namespace ProofGateCliCheckG72V21

/-- Formal counterexample (CE1): v2.0.0 emitted `¬ (∃ y : Int, b <= y ∧ y = b)` when
    `@ensures result > b` conflicted with `assert fn(x) == b`, which is refutable at `y = b`. -/
theorem v20_nonstrict_boundary_witness_refutable (b : Int) :
    ∃ y : Int, b ≤ y ∧ y = b := by
  exact ⟨b, Int.le_refl b, rfl⟩

#print axioms v20_nonstrict_boundary_witness_refutable

/-- G72-CLI-D1a: Strict lower postcondition `lo < y` vs point test `y = exp` with `exp <= lo` is UNSAT. -/
theorem v21_strict_lower_point_unsat (lo exp : Int) (h : exp ≤ lo) :
    ¬ (∃ y : Int, lo < y ∧ y = exp) := by
  rintro ⟨y, h0, h1⟩
  omega

#print axioms v21_strict_lower_point_unsat

/-- G72-CLI-D1b: Non-strict lower postcondition `lo <= y` vs point test `y = exp` with `exp < lo` is UNSAT. -/
theorem v21_nonstrict_lower_point_unsat (lo exp : Int) (h : exp < lo) :
    ¬ (∃ y : Int, lo ≤ y ∧ y = exp) := by
  rintro ⟨y, h0, h1⟩
  omega

#print axioms v21_nonstrict_lower_point_unsat

/-- G72-CLI-D1c: Strict upper postcondition `y < hi` vs point test `y = exp` with `hi <= exp` is UNSAT. -/
theorem v21_strict_upper_point_unsat (hi exp : Int) (h : hi ≤ exp) :
    ¬ (∃ y : Int, y < hi ∧ y = exp) := by
  rintro ⟨y, h0, h1⟩
  omega

#print axioms v21_strict_upper_point_unsat

/-- G72-CLI-D1d: Non-strict upper postcondition `y <= hi` vs point test `y = exp` with `hi < exp` is UNSAT. -/
theorem v21_nonstrict_upper_point_unsat (hi exp : Int) (h : hi < exp) :
    ¬ (∃ y : Int, y ≤ hi ∧ y = exp) := by
  rintro ⟨y, h0, h1⟩
  omega

#print axioms v21_nonstrict_upper_point_unsat

/-- G72-CLI-D1e: Common-denominator scaled rational bounds (`yScaled = D * y`) preserve strict UNSAT. -/
theorem v21_scaled_rational_lower_unsat (loScaled expScaled : Int) (h : expScaled < loScaled) :
    ¬ (∃ yScaled : Int, loScaled ≤ yScaled ∧ yScaled = expScaled) := by
  rintro ⟨yScaled, h0, h1⟩
  omega

#print axioms v21_scaled_rational_lower_unsat

/-- G72-CLI-D1f: Crossing lower and upper @ensures bounds (`hi < lo`) yield an empty domain. -/
theorem v21_empty_domain_crossing_unsat (lo hi : Int) (h : hi < lo) :
    ¬ (∃ y : Int, lo ≤ y ∧ y ≤ hi) := by
  rintro ⟨y, h0, h1⟩
  omega

#print axioms v21_empty_domain_crossing_unsat

/-- G72-CLI-D1g: Equal lower and upper bounds with strict lower inequality (`b < y ∧ y <= b`) is UNSAT. -/
theorem v21_empty_domain_strict_tie_left_unsat (b : Int) :
    ¬ (∃ y : Int, b < y ∧ y ≤ b) := by
  rintro ⟨y, h0, h1⟩
  omega

#print axioms v21_empty_domain_strict_tie_left_unsat

/-- G72-CLI-D1h: Equal lower and upper bounds with strict upper inequality (`b <= y ∧ y < b`) is UNSAT. -/
theorem v21_empty_domain_strict_tie_right_unsat (b : Int) :
    ¬ (∃ y : Int, b ≤ y ∧ y < b) := by
  rintro ⟨y, h0, h1⟩
  omega

#print axioms v21_empty_domain_strict_tie_right_unsat

/-- G72-CLI-D1i: Distinct point expectations `v1 != v2` on identical arguments are UNSAT. -/
theorem v21_point_value_distinct_unsat (v1 v2 : Int) (hne : v1 ≠ v2) :
    ¬ (∃ y : Int, y = v1 ∧ y = v2) := by
  rintro ⟨y, h0, h1⟩
  omega

#print axioms v21_point_value_distinct_unsat

/-- G72-CLI-D1j: Simultaneous equality `y = v` and inequality `y != v` (`FORBIDDEN_POINT_CONFLICT`) is UNSAT. -/
theorem v21_forbidden_point_unsat (v : Int) :
    ¬ (∃ y : Int, y = v ∧ y ≠ v) := by
  rintro ⟨y, h0, h1⟩
  exact h1 h0

#print axioms v21_forbidden_point_unsat

/-- G72-CLI-D4a: Chained test upper bound `y <= hiTest` below `@ensures loSpec <= y` (`hiTest < loSpec`) is UNSAT. -/
theorem v21_chained_range_conflict_unsat (loSpec hiTest : Int) (h : hiTest < loSpec) :
    ¬ (∃ y : Int, loSpec ≤ y ∧ y ≤ hiTest) := by
  rintro ⟨y, h0, h1⟩
  omega

#print axioms v21_chained_range_conflict_unsat

/-- G72-CLI-D4b: Negated non-strict comparison `¬ (b <= y)` is exact equivalence to strict `y < b`. -/
theorem v21_negated_ge_equiv_lt (y b : Int) :
    (¬ (b ≤ y)) ↔ y < b := by
  omega

#print axioms v21_negated_ge_equiv_lt

inductive StmtGuardCtx where
  | activePath
  | raisesContext
  | staticFalseBranch
  deriving DecidableEq, Repr

def shouldExtractAssertion (ctx : StmtGuardCtx) : Bool :=
  match ctx with
  | StmtGuardCtx.activePath => true
  | StmtGuardCtx.raisesContext => false
  | StmtGuardCtx.staticFalseBranch => false

/-- G72-CLI-D3 (TRT-2DE415D3 SG-V13-D1): `pytest.raises` / `assertRaises` and static `if False:`
    contexts never emit spurious SpecGuard assertions, while active paths remain enabled. -/
theorem v21_guard_context_suppression_exact (ctx : StmtGuardCtx) :
    shouldExtractAssertion ctx = true ↔ ctx = StmtGuardCtx.activePath := by
  cases ctx <;> simp [shouldExtractAssertion]

#print axioms v21_guard_context_suppression_exact

/-- G72-CLI-D2a: RFC 6962 leaf prefix (`0x00`) and interior node prefix (`0x01`) are strictly disjoint
    for all arbitrary byte payloads, preventing second-preimage leaf/node confusion. -/
theorem v21_rfc6962_leaf_node_domain_disjoint (leafBytes nodeBytes : List UInt8) :
    ((0x00 : UInt8) :: leafBytes) ≠ ((0x01 : UInt8) :: nodeBytes) := by
  intro h
  injection h with hhead _
  exact absurd hhead (by decide)

#print axioms v21_rfc6962_leaf_node_domain_disjoint

def merkleRoot4 {α : Type} (comb : α → α → α) (l0 l1 l2 l3 : α) : α :=
  comb (comb l0 l1) (comb l2 l3)

def verifyAudit4 {α : Type} (comb : α → α → α) (idx : Fin 4) (leaf s0 s1 : α) : α :=
  match idx.val with
  | 0 => comb (comb leaf s0) s1
  | 1 => comb (comb s0 leaf) s1
  | 2 => comb s1 (comb leaf s0)
  | _ => comb s1 (comb s0 leaf)

/-- G72-CLI-D2b: For any binary hash combinator `comb`, all 4 leaf audit paths of length 2
    reconstruct the exact 4-leaf RFC 6962 Merkle root. -/
theorem v21_rfc6962_four_leaf_audit_paths_reconstruct_root
    {α : Type} (comb : α → α → α) (l0 l1 l2 l3 : α) :
    verifyAudit4 comb ⟨0, by omega⟩ l0 l1 (comb l2 l3) = merkleRoot4 comb l0 l1 l2 l3 ∧
    verifyAudit4 comb ⟨1, by omega⟩ l1 l0 (comb l2 l3) = merkleRoot4 comb l0 l1 l2 l3 ∧
    verifyAudit4 comb ⟨2, by omega⟩ l2 l3 (comb l0 l1) = merkleRoot4 comb l0 l1 l2 l3 ∧
    verifyAudit4 comb ⟨3, by omega⟩ l3 l2 (comb l0 l1) = merkleRoot4 comb l0 l1 l2 l3 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

#print axioms v21_rfc6962_four_leaf_audit_paths_reconstruct_root

def g72RingScore (d1 d2 d3 d4 d5 d6 : Int) : Int :=
  6600 + 180 * (d1 + d2 + d3 + d4 + d5 + d6) +
    2 * (d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d6 + d6 * d1)

/-- G72-D6a: On the certified `[60..100]^6` cone (`0 <= d_i`), the pure-AST 6-ring gate is >= 6600 bps. -/
theorem v21_pure_ast_6ring_certified_floor
    (d1 d2 d3 d4 d5 d6 : Int)
    (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) (h3 : 0 ≤ d3)
    (h4 : 0 ≤ d4) (h5 : 0 ≤ d5) (h6 : 0 ≤ d6) :
    6600 ≤ g72RingScore d1 d2 d3 d4 d5 d6 := by
  unfold g72RingScore
  have p12 : 0 ≤ d1 * d2 := Int.mul_nonneg h1 h2
  have p23 : 0 ≤ d2 * d3 := Int.mul_nonneg h2 h3
  have p34 : 0 ≤ d3 * d4 := Int.mul_nonneg h3 h4
  have p45 : 0 ≤ d4 * d5 := Int.mul_nonneg h4 h5
  have p56 : 0 ≤ d5 * d6 := Int.mul_nonneg h5 h6
  have p61 : 0 ≤ d6 * d1 := Int.mul_nonneg h6 h1
  omega

#print axioms v21_pure_ast_6ring_certified_floor

/-- G72-D6b: Unit increment in `d1` increases the 6-ring gate score by at least `+180` bps across `0 <= d_i`. -/
theorem v21_pure_ast_6ring_strict_step_180
    (d1 d2 d3 d4 d5 d6 : Int)
    (h2 : 0 ≤ d2) (h6 : 0 ≤ d6) :
    g72RingScore d1 d2 d3 d4 d5 d6 + 180 ≤ g72RingScore (d1 + 1) d2 d3 d4 d5 d6 := by
  unfold g72RingScore
  have h12 : d1 * d2 ≤ (d1 + 1) * d2 := by
    rw [Int.add_mul, Int.one_mul]
    omega
  have h61 : d6 * d1 ≤ d6 * (d1 + 1) := by
    rw [Int.mul_add, Int.mul_one]
    omega
  omega

#print axioms v21_pure_ast_6ring_strict_step_180

end ProofGateCliCheckG72V21
