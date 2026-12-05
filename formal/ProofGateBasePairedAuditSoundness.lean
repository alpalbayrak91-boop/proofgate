/-!
# ProofGate Base-Aware Numeral & Paired-Condition Calibration Soundness

What this file PROVES universally (via `omega` / `Int.ediv_le_ediv` / algebra, zero `sorry`):
1. `both_correct_le_ranking`: For any threshold `thr` and score pair `(v, inv)`,
   `v >= thr` and `inv < thr` implies `v > inv` (hence thresholded both-correct accuracy
   can never exceed ranking accuracy, so `calibration_gap >= 0`).
2. `radix_hex_dec_gap_positive`: For any positive tens digit `d >= 1` and units digit `u`,
   base-16 `(16 * d + u)` strictly exceeds base-10 `(10 * d + u)` by `6 * d > 0`.
3. `gate_pass_monotone_a`, `gate_pass_monotone_b`, `gate_pass_monotone_c`,
   `gate_pass_monotone_d`: On the passing domain `[6000, 10000]^4`,
   `proofgateBasePairedGateBps` is strictly increasing in every coordinate.
4. `gate_pass_range_bounds`: On `[6000, 10000]^4`, `proofgateBasePairedGateBps` lies in
   `[25440, 44000]`.
5. `gate_fail_closed_negative`: Whenever any coordinate is outside `[6000, 10000]`,
   `proofgateBasePairedGateBps` is strictly negative (`<= -26800 < 0 < 25440`).
6. `dedup_mean_le_any_cluster_bps`: For any positive cluster with `0 <= hits <= size` and
   `size >= 1`, the scaled cluster-mean recall `(hits * 10000) / size` never exceeds the
   scaled cluster-any indicator (`0` if `hits = 0`, `10000` if `hits >= 1`).

What this file does NOT prove:
- It does not formalize IEEE-754 floating-point parsing or Python's `int(s, base)` runtime;
  those runtime guards are tested in `github/proofgate/tests/test_base_paired_audit_gate.py`.
- `t01_gate_witnesses` is a finite computational (`decide`) boundary witness check.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace AlpLab.Konu5.BasePairedAudit

def proofgateBasePairedGateBps (a b c d : Int) : Int :=
  if a < 0 ∨ a > 10000 ∨ b < 0 ∨ b > 10000 ∨ c < 0 ∨ c > 10000 ∨ d < 0 ∨ d > 10000 then
    -29800
  else if a < 6000 ∨ b < 6000 ∨ c < 6000 ∨ d < 6000 then
    -26800
  else
    a + b + c + d + ((a * b + b * c + c * d + d * a) / 100000)

theorem both_correct_le_ranking (v inv thr : Int) (hv : v >= thr) (hi : inv < thr) : v > inv := by
  omega

theorem radix_hex_dec_gap_positive (d u : Int) (hd : d >= 1) :
    (16 * d + u) - (10 * d + u) = 6 * d ∧ (16 * d + u) > (10 * d + u) := by
  omega

theorem t01_gate_witnesses :
    proofgateBasePairedGateBps 10000 10000 10000 10000 = 44000 ∧
    proofgateBasePairedGateBps 6000 6000 6000 6000 = 25440 ∧
    proofgateBasePairedGateBps 5999 10000 10000 10000 = -26800 ∧
    proofgateBasePairedGateBps 10001 10000 10000 10000 = -29800 := by
  decide

theorem gate_pass_monotone_a (a b c d : Int)
    (ha1 : 6000 <= a) (ha2 : a < 10000)
    (hb1 : 6000 <= b) (hb2 : b <= 10000)
    (hc1 : 6000 <= c) (hc2 : c <= 10000)
    (hd1 : 6000 <= d) (hd2 : d <= 10000) :
    proofgateBasePairedGateBps (a + 1) b c d > proofgateBasePairedGateBps a b c d := by
  unfold proofgateBasePairedGateBps
  have h1 : ¬(a + 1 < 0 ∨ a + 1 > 10000 ∨ b < 0 ∨ b > 10000 ∨ c < 0 ∨ c > 10000 ∨ d < 0 ∨ d > 10000) := by omega
  have h2 : ¬(a + 1 < 6000 ∨ b < 6000 ∨ c < 6000 ∨ d < 6000) := by omega
  have h3 : ¬(a < 0 ∨ a > 10000 ∨ b < 0 ∨ b > 10000 ∨ c < 0 ∨ c > 10000 ∨ d < 0 ∨ d > 10000) := by omega
  have h4 : ¬(a < 6000 ∨ b < 6000 ∨ c < 6000 ∨ d < 6000) := by omega
  simp only [h1, h2, h3, h4, ite_false]
  have hmul1 : (a + 1) * b = a * b + b := by rw [Int.add_mul, Int.one_mul]
  have hmul2 : d * (a + 1) = d * a + d := by rw [Int.mul_add, Int.mul_one]
  have hnum : a * b + b * c + c * d + d * a <= (a + 1) * b + b * c + c * d + d * (a + 1) := by
    rw [hmul1, hmul2]; omega
  have hdiv : (a * b + b * c + c * d + d * a) / 100000 <= ((a + 1) * b + b * c + c * d + d * (a + 1)) / 100000 := by
    exact Int.ediv_le_ediv (by decide) hnum
  omega

theorem gate_pass_monotone_b (a b c d : Int)
    (ha1 : 6000 <= a) (ha2 : a <= 10000)
    (hb1 : 6000 <= b) (hb2 : b < 10000)
    (hc1 : 6000 <= c) (hc2 : c <= 10000)
    (hd1 : 6000 <= d) (hd2 : d <= 10000) :
    proofgateBasePairedGateBps a (b + 1) c d > proofgateBasePairedGateBps a b c d := by
  unfold proofgateBasePairedGateBps
  have h1 : ¬(a < 0 ∨ a > 10000 ∨ b + 1 < 0 ∨ b + 1 > 10000 ∨ c < 0 ∨ c > 10000 ∨ d < 0 ∨ d > 10000) := by omega
  have h2 : ¬(a < 6000 ∨ b + 1 < 6000 ∨ c < 6000 ∨ d < 6000) := by omega
  have h3 : ¬(a < 0 ∨ a > 10000 ∨ b < 0 ∨ b > 10000 ∨ c < 0 ∨ c > 10000 ∨ d < 0 ∨ d > 10000) := by omega
  have h4 : ¬(a < 6000 ∨ b < 6000 ∨ c < 6000 ∨ d < 6000) := by omega
  simp only [h1, h2, h3, h4, ite_false]
  have hmul1 : a * (b + 1) = a * b + a := by rw [Int.mul_add, Int.mul_one]
  have hmul2 : (b + 1) * c = b * c + c := by rw [Int.add_mul, Int.one_mul]
  have hnum : a * b + b * c + c * d + d * a <= a * (b + 1) + (b + 1) * c + c * d + d * a := by
    rw [hmul1, hmul2]; omega
  have hdiv : (a * b + b * c + c * d + d * a) / 100000 <= (a * (b + 1) + (b + 1) * c + c * d + d * a) / 100000 := by
    exact Int.ediv_le_ediv (by decide) hnum
  omega

theorem gate_pass_monotone_c (a b c d : Int)
    (ha1 : 6000 <= a) (ha2 : a <= 10000)
    (hb1 : 6000 <= b) (hb2 : b <= 10000)
    (hc1 : 6000 <= c) (hc2 : c < 10000)
    (hd1 : 6000 <= d) (hd2 : d <= 10000) :
    proofgateBasePairedGateBps a b (c + 1) d > proofgateBasePairedGateBps a b c d := by
  unfold proofgateBasePairedGateBps
  have h1 : ¬(a < 0 ∨ a > 10000 ∨ b < 0 ∨ b > 10000 ∨ c + 1 < 0 ∨ c + 1 > 10000 ∨ d < 0 ∨ d > 10000) := by omega
  have h2 : ¬(a < 6000 ∨ b < 6000 ∨ c + 1 < 6000 ∨ d < 6000) := by omega
  have h3 : ¬(a < 0 ∨ a > 10000 ∨ b < 0 ∨ b > 10000 ∨ c < 0 ∨ c > 10000 ∨ d < 0 ∨ d > 10000) := by omega
  have h4 : ¬(a < 6000 ∨ b < 6000 ∨ c < 6000 ∨ d < 6000) := by omega
  simp only [h1, h2, h3, h4, ite_false]
  have hmul1 : b * (c + 1) = b * c + b := by rw [Int.mul_add, Int.mul_one]
  have hmul2 : (c + 1) * d = c * d + d := by rw [Int.add_mul, Int.one_mul]
  have hnum : a * b + b * c + c * d + d * a <= a * b + b * (c + 1) + (c + 1) * d + d * a := by
    rw [hmul1, hmul2]; omega
  have hdiv : (a * b + b * c + c * d + d * a) / 100000 <= (a * b + b * (c + 1) + (c + 1) * d + d * a) / 100000 := by
    exact Int.ediv_le_ediv (by decide) hnum
  omega

theorem gate_pass_monotone_d (a b c d : Int)
    (ha1 : 6000 <= a) (ha2 : a <= 10000)
    (hb1 : 6000 <= b) (hb2 : b <= 10000)
    (hc1 : 6000 <= c) (hc2 : c <= 10000)
    (hd1 : 6000 <= d) (hd2 : d < 10000) :
    proofgateBasePairedGateBps a b c (d + 1) > proofgateBasePairedGateBps a b c d := by
  unfold proofgateBasePairedGateBps
  have h1 : ¬(a < 0 ∨ a > 10000 ∨ b < 0 ∨ b > 10000 ∨ c < 0 ∨ c > 10000 ∨ d + 1 < 0 ∨ d + 1 > 10000) := by omega
  have h2 : ¬(a < 6000 ∨ b < 6000 ∨ c < 6000 ∨ d + 1 < 6000) := by omega
  have h3 : ¬(a < 0 ∨ a > 10000 ∨ b < 0 ∨ b > 10000 ∨ c < 0 ∨ c > 10000 ∨ d < 0 ∨ d > 10000) := by omega
  have h4 : ¬(a < 6000 ∨ b < 6000 ∨ c < 6000 ∨ d < 6000) := by omega
  simp only [h1, h2, h3, h4, ite_false]
  have hmul1 : c * (d + 1) = c * d + c := by rw [Int.mul_add, Int.mul_one]
  have hmul2 : (d + 1) * a = d * a + a := by rw [Int.add_mul, Int.one_mul]
  have hnum : a * b + b * c + c * d + d * a <= a * b + b * c + c * (d + 1) + (d + 1) * a := by
    rw [hmul1, hmul2]; omega
  have hdiv : (a * b + b * c + c * d + d * a) / 100000 <= (a * b + b * c + c * (d + 1) + (d + 1) * a) / 100000 := by
    exact Int.ediv_le_ediv (by decide) hnum
  omega

private theorem mul_le_mul_nonneg {x1 x2 y1 y2 : Int}
    (hx0 : 0 <= x1) (hx : x1 <= x2) (hy0 : 0 <= y1) (hy : y1 <= y2) :
    x1 * y1 <= x2 * y2 := by
  have h1 : x1 * y1 <= x2 * y1 := Int.mul_le_mul_of_nonneg_right hx hy0
  have hx2 : 0 <= x2 := Int.le_trans hx0 hx
  have h2 : x2 * y1 <= x2 * y2 := Int.mul_le_mul_of_nonneg_left hy hx2
  exact Int.le_trans h1 h2

theorem gate_pass_range_bounds (a b c d : Int)
    (ha1 : 6000 <= a) (ha2 : a <= 10000)
    (hb1 : 6000 <= b) (hb2 : b <= 10000)
    (hc1 : 6000 <= c) (hc2 : c <= 10000)
    (hd1 : 6000 <= d) (hd2 : d <= 10000) :
    25440 <= proofgateBasePairedGateBps a b c d ∧ proofgateBasePairedGateBps a b c d <= 44000 := by
  unfold proofgateBasePairedGateBps
  have h1 : ¬(a < 0 ∨ a > 10000 ∨ b < 0 ∨ b > 10000 ∨ c < 0 ∨ c > 10000 ∨ d < 0 ∨ d > 10000) := by omega
  have h2 : ¬(a < 6000 ∨ b < 6000 ∨ c < 6000 ∨ d < 6000) := by omega
  simp only [h1, h2, ite_false]
  have hab_lo : 6000 * 6000 <= a * b := mul_le_mul_nonneg (by decide) ha1 (by decide) hb1
  have hbc_lo : 6000 * 6000 <= b * c := mul_le_mul_nonneg (by decide) hb1 (by decide) hc1
  have hcd_lo : 6000 * 6000 <= c * d := mul_le_mul_nonneg (by decide) hc1 (by decide) hd1
  have hda_lo : 6000 * 6000 <= d * a := mul_le_mul_nonneg (by decide) hd1 (by decide) ha1
  have hab_hi : a * b <= 10000 * 10000 := mul_le_mul_nonneg (by omega) ha2 (by omega) hb2
  have hbc_hi : b * c <= 10000 * 10000 := mul_le_mul_nonneg (by omega) hb2 (by omega) hc2
  have hcd_hi : c * d <= 10000 * 10000 := mul_le_mul_nonneg (by omega) hc2 (by omega) hd2
  have hda_hi : d * a <= 10000 * 10000 := mul_le_mul_nonneg (by omega) hd2 (by omega) ha2
  have hlo : (144000000 : Int) / 100000 <= (a * b + b * c + c * d + d * a) / 100000 := by
    exact Int.ediv_le_ediv (by decide) (by omega)
  have hhi : (a * b + b * c + c * d + d * a) / 100000 <= (400000000 : Int) / 100000 := by
    exact Int.ediv_le_ediv (by decide) (by omega)
  omega

theorem gate_fail_closed_negative (a b c d : Int)
    (hfail : a < 6000 ∨ a > 10000 ∨ b < 6000 ∨ b > 10000 ∨ c < 6000 ∨ c > 10000 ∨ d < 6000 ∨ d > 10000) :
    proofgateBasePairedGateBps a b c d <= -26800 := by
  unfold proofgateBasePairedGateBps
  split
  · omega
  · split
    · omega
    · exfalso; omega

theorem dedup_mean_le_any_cluster_bps (hits size : Nat) (_hsize : 1 <= size) (hle : hits <= size) :
    (hits * 10000) / size <= (if hits = 0 then 0 else 10000) := by
  by_cases hz : hits = 0
  · subst hz; simp
  · simp only [hz, ite_false]
    exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right 10000 hle)

#print axioms both_correct_le_ranking
#print axioms radix_hex_dec_gap_positive
#print axioms t01_gate_witnesses
#print axioms gate_pass_monotone_a
#print axioms gate_pass_monotone_b
#print axioms gate_pass_monotone_c
#print axioms gate_pass_monotone_d
#print axioms gate_pass_range_bounds
#print axioms gate_fail_closed_negative
#print axioms dedup_mean_le_any_cluster_bps

end AlpLab.Konu5.BasePairedAudit
