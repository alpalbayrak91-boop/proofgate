-- StratCCB1818888PureInitAudit.lean
-- Pure-Init Lean 4 audit witnesses for STRAT-CCB1818888 (pnv-003, sf-023, sf-061, sf-015, sf-076)

namespace StratCCB1818888

/-- pnv-003: For any positive rational threshold p/q (with p > 0, q > 0),
    choosing x = q + 1 gives 1/x < p/q (cleared: q < p * x).
    Hence A = {(x,0)} and B = {(x, 1/x) : x > 0} have no uniform positive distance gap. -/
theorem pnv003_hyperbola_beats_rational (p q : Nat) (hp : 0 < p) :
    ∃ x : Nat, 0 < x ∧ q < p * x := by
  refine ⟨q + 1, Nat.succ_pos q, ?_⟩
  have h1 : 1 * (q + 1) ≤ p * (q + 1) := Nat.mul_le_mul_right (q + 1) hp
  omega

/-- sf-023: Vacuous n = 0 boundary (empty product = 1, empty sum = 0 >= 0).
    Finite arithmetic check via decide. -/
theorem sf023_empty_boundary :
    ([] : List Nat).foldl (· * ·) 1 = 1 ∧ ([] : List Nat).foldl (· + ·) 0 ≥ 0 := by
  decide

/-- sf-061: Exact complex algebraic identity (x + 7i)(x - 7i) = x^2 + 49
    for arbitrary x = u + v*i (u, v : Int), split into real and imaginary parts. -/
theorem sf061_complex_pair_identity (u v : Int) :
    (u * u - (v + 7) * (v - 7) = u * u - v * v + 49) ∧
    (u * (v - 7) + (v + 7) * u = 2 * (u * v)) := by
  constructor
  · rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm v 7]
    omega
  · rw [Int.mul_sub, Int.add_mul, Int.mul_comm v u, Int.mul_comm 7 u]
    omega

/-- sf-015: Concrete counter-witness (a, b, c) = (1, 2, 4) showing NL RHS (17/4)
    differs from Candidate Lean RHS (5 = 20/4). Finite check via decide. -/
theorem sf015_rhs_mismatch_cleared_1_2_4 :
    let a : Nat := 1
    let b : Nat := 2
    let c : Nat := 4
    let nl_rhs_num : Nat := b * b * c + c * a * c + a * a * b
    let cand_rhs_num : Nat := a * c * a + b * a * b + c * b * c
    nl_rhs_num ≠ cand_rhs_num := by
  decide

/-- sf-076: Under divisibility (a*b + 1) | (a^2 + b^2), exact natural quotient
    x^2 = (a^2 + b^2) / (a*b + 1) is equivalent to cleared-denominator equality
    x^2 * (a*b + 1) = a^2 + b^2 (which matches the Real cast equality). -/
theorem sf076_div_iff_mul_under_dvd (a b x : Nat)
    (hdvd : (a * b + 1) ∣ (a * a + b * b)) :
    x * x = (a * a + b * b) / (a * b + 1) ↔
    x * x * (a * b + 1) = a * a + b * b := by
  rcases hdvd with ⟨q, hq⟩
  have hpos : 0 < a * b + 1 := Nat.succ_pos (a * b)
  have hdiv : (a * a + b * b) / (a * b + 1) = q := by
    rw [hq, Nat.mul_div_cancel_left q hpos]
  rw [hdiv, hq]
  constructor
  · intro h
    rw [h, Nat.mul_comm]
  · intro h
    rw [Nat.mul_comm (a * b + 1) q] at h
    exact Nat.eq_of_mul_eq_mul_right hpos h

#print axioms pnv003_hyperbola_beats_rational
#print axioms sf023_empty_boundary
#print axioms sf061_complex_pair_identity
#print axioms sf015_rhs_mismatch_cleared_1_2_4
#print axioms sf076_div_iff_mul_under_dvd

end StratCCB1818888
