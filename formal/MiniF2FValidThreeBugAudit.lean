-- SPDX-License-Identifier: MIT
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace MiniF2FValidThreeBugAudit

/--
Bug 1a (`MiniF2F/Valid/amc12a_2020_p13.lean` @ commit 5746b7d6c47855ce1294bed87329618ff7f1bc31):
Exact negation of the verbatim upstream theorem statement.
Because `a b c : ℕ` with `1 < a, b, c`, every `1 / a`, `1 / b`, `1 / c`, `1 / 36` is `ℕ` floor
division equal to `0`, reducing `h₂` to `1 = 1`. Counterexample: `a = 2, b = 2, c = 2, n = 2`.
-/
theorem not_upstream_amc12a_2020_p13 :
    ¬ (∀ (a b c : ℕ) (n : NNReal),
      n ≠ 1 →
      (1 < a ∧ 1 < b ∧ 1 < c) →
      (n * (n * n ^ (1 / c)) ^ (1 / b)) ^ (1 / a) = (n ^ 25) ^ (1 / 36) →
      b = 3) := by
  intro h
  have hne : (2 : NNReal) ≠ 1 := by norm_num
  have h1 : 1 < (2 : ℕ) ∧ 1 < (2 : ℕ) ∧ 1 < (2 : ℕ) := by decide
  have h2 : ((2 : NNReal) * ((2 : NNReal) * (2 : NNReal) ^ (1 / (2 : ℕ))) ^ (1 / (2 : ℕ))) ^ (1 / (2 : ℕ)) =
      ((2 : NNReal) ^ 25) ^ (1 / (36 : ℕ)) := by
    norm_num
  have hb : (2 : ℕ) = 3 := h 2 2 2 2 hne h1 h2
  omega

/--
Bug 1b (`MiniF2F/Valid/amc12a_2020_p13.lean` residual `n = 0` bug):
Even after fixing the exponents to real division `1 / (c : ℝ)` via `Real.rpow`,
allowing `0 ≤ n` with only `n ≠ 1` (missing `0 < n`, as in `n : NNReal` with `n ≠ 1`)
STILL fails at `n = 0, a = 2, b = 2, c = 2`.
-/
theorem not_amc12a_2020_p13_rpow_without_pos :
    ¬ (∀ (a b c : ℕ) (n : ℝ),
      0 ≤ n → n ≠ 1 →
      (1 < a ∧ 1 < b ∧ 1 < c) →
      (n * (n * n ^ ((1 : ℝ) / (c : ℝ))) ^ ((1 : ℝ) / (b : ℝ))) ^ ((1 : ℝ) / (a : ℝ)) =
        (n ^ (25 : ℝ)) ^ ((1 : ℝ) / (36 : ℝ)) →
      b = 3) := by
  intro h
  have hnn : (0 : ℝ) ≤ 0 := le_rfl
  have hne : (0 : ℝ) ≠ 1 := zero_ne_one
  have h1 : 1 < (2 : ℕ) ∧ 1 < (2 : ℕ) ∧ 1 < (2 : ℕ) := by decide
  have h2 : ((0 : ℝ) * ((0 : ℝ) * (0 : ℝ) ^ ((1 : ℝ) / ((2 : ℕ) : ℝ))) ^ ((1 : ℝ) / ((2 : ℕ) : ℝ))) ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)) =
      ((0 : ℝ) ^ (25 : ℝ)) ^ ((1 : ℝ) / (36 : ℝ)) := by
    have hpos2 : ((1 : ℝ) / ((2 : ℕ) : ℝ)) ≠ 0 := by norm_num
    have hpos25 : (25 : ℝ) ≠ 0 := by norm_num
    have hpos36 : ((1 : ℝ) / (36 : ℝ)) ≠ 0 := by norm_num
    rw [Real.zero_rpow hpos2, mul_zero, Real.zero_rpow hpos2, mul_zero, Real.zero_rpow hpos2,
        Real.zero_rpow hpos25, Real.zero_rpow hpos36]
  have hb : (2 : ℕ) = 3 := h 2 2 2 0 hnn hne h1 h2
  omega

/--
Bug 2 (`MiniF2F/Valid/aime_1988_p3.lean` @ commit 5746b7d6c47855ce1294bed87329618ff7f1bc31):
Exact negation of the verbatim upstream theorem statement.
At `x = 1`, `0 < 1` holds, `Real.logb 8 1 = 0 = Real.logb 2 1`, and `Real.logb b 0 = 0`,
so `h₁` reduces to `0 = 0`, while the conclusion `0 ^ 2 = 27` is false.
-/
theorem not_upstream_aime_1988_p3 :
    ¬ (∀ (x : ℝ),
      0 < x →
      Real.logb 2 (Real.logb 8 x) = Real.logb 8 (Real.logb 2 x) →
      Real.logb 2 x ^ 2 = 27) := by
  intro h
  have h0 : (0 : ℝ) < 1 := zero_lt_one
  have h1 : Real.logb 2 (Real.logb 8 1) = Real.logb 8 (Real.logb 2 1) := by
    simp [Real.logb_one, Real.logb_zero]
  have hconcl : Real.logb 2 1 ^ 2 = 27 := h 1 h0 h1
  rw [Real.logb_one] at hconcl
  norm_num at hconcl

/--
Bug 3a (`MiniF2F/Valid/imo_1967_p3.lean` @ commit 5746b7d6c47855ce1294bed87329618ff7f1bc31):
Exact negation of the verbatim upstream theorem statement.
Because `∏` binds tighter (prec 67) than `-` (prec 65), `∏ i ∈ Finset.Icc 1 n, c (m + i) - c k`
parses as `(∏ i ∈ Finset.Icc 1 n, c (m + i)) - c k`.
Counterexample: `k = 1, m = 3, n = 2`, giving `12 ∣ 598`, which is false (`598 % 12 = 10`).
-/
theorem not_upstream_imo_1967_p3 :
    ¬ (∀ (k m n : ℕ) (c : ℕ → ℕ),
      (0 < k ∧ 0 < m ∧ 0 < n) →
      (∀ s, c s = s * (s + 1)) →
      Nat.Prime (k + m + 1) →
      n + 1 < k + m + 1 →
      (∏ i ∈ Finset.Icc 1 n, c i) ∣ ∏ i ∈ Finset.Icc 1 n, c (m + i) - c k) := by
  intro h
  have hdvd := h 1 3 2 (fun s => s * (s + 1)) (by decide) (fun _ => rfl) (by decide) (by decide)
  have hlhs : (∏ i ∈ Finset.Icc 1 2, i * (i + 1)) = 12 := by decide
  have hrhs : (∏ i ∈ Finset.Icc 1 2, (3 + i) * (3 + i + 1) - 1 * (1 + 1)) = 598 := by decide
  rw [hlhs, hrhs] at hdvd
  exact (by decide : ¬ (12 ∣ 598)) hdvd

/--
Confirming Lean 4's exact parse tree for `imo_1967_p3`: the unparenthesized RHS is
definitionally equal to `(∏ i ∈ Finset.Icc 1 n, c (m + i)) - c k`.
-/
theorem imo_1967_p3_parse_confirm (k m n : ℕ) (c : ℕ → ℕ) :
    (∏ i ∈ Finset.Icc 1 n, c (m + i) - c k) =
    ((∏ i ∈ Finset.Icc 1 n, c (m + i)) - c k) := rfl

/--
Bug 3b (`imo_1967_p3` secondary `ℕ` truncation degeneracy):
Even if parentheses are added in `ℕ`, whenever `m + n < k` (e.g. `k = 5, m = 1, n = 2`),
every factor `c (m + i) - c k` truncates to `0` in `ℕ`, collapsing the product to `0`,
whereas in `ℤ` the intended product is `(-24) * (-18) = 432 = 12 * 36`.
-/
theorem imo_1967_p3_nat_sub_degeneracy :
    (∏ i ∈ Finset.Icc 1 2, ((1 + i) * (1 + i + 1) - 5 * (5 + 1))) = 0 ∧
    (∏ i ∈ Finset.Icc 1 2, (((1 + i) * (1 + i + 1) : ℤ) - (5 * (5 + 1) : ℤ))) = 432 := by
  decide

/--
Positive sanity check on the intended `ℤ`-lifted statement at `(k, m, n) = (1, 3, 2)`:
`(2 * 6 : ℤ) = 12` divides `(20 - 2) * (30 - 2) = 504 = 12 * 42`.
-/
theorem imo_1967_p3_intended_witness_1_3_2 :
    ((∏ i ∈ Finset.Icc 1 2, i * (i + 1)) : ℤ) ∣
      (∏ i ∈ Finset.Icc 1 2, (((3 + i) * (3 + i + 1) : ℤ) - (1 * (1 + 1) : ℤ))) := by
  decide

#print axioms not_upstream_amc12a_2020_p13
#print axioms not_amc12a_2020_p13_rpow_without_pos
#print axioms not_upstream_aime_1988_p3
#print axioms not_upstream_imo_1967_p3
#print axioms imo_1967_p3_parse_confirm
#print axioms imo_1967_p3_nat_sub_degeneracy
#print axioms imo_1967_p3_intended_witness_1_3_2

end MiniF2FValidThreeBugAudit
