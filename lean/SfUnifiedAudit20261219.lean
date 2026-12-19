/-
  STRAT-EDA9DDDA1D: Unified Lean 4 Statement Faithfulness Audit
  Items: sf-062 (UNFAITHFUL), sf-075 (FAITHFUL), sf-063 (UNFAITHFUL), sf-074 (FAITHFUL)
  Pure-Init Lean 4 (zero external dependencies, zero sorry).
-/

namespace StratEda9ddda1dUnifiedAudit

/-! ### 1. sf-062: Quantifier Reversal (`∀ t ≤ n` -> `∃ t ≤ n`) and Dyadic Pole Collapse -/

/-- Rational multiple `num / den` (with `den > 0`) of `π` belongs to dyadic pole set `S_t = {k * π / 2^t | k ∈ ℤ}`
    iff there exists `k : Int` with `num * 2^t = k * den`. -/
def inDyadicPole (num den : Int) (t : Nat) : Prop :=
  ∃ k : Int, num * (Int.ofNat (2 ^ t)) = k * den

def sf062UniversalHyp (n : Nat) (num den : Int) : Prop :=
  ∀ t : Nat, t ≤ n → ¬ inDyadicPole num den t

def sf062ExistentialHyp (n : Nat) (num den : Int) : Prop :=
  ∃ t : Nat, t ≤ n ∧ ¬ inDyadicPole num den t

theorem sf062_pole_monotone (num den : Int) (t : Nat) :
    inDyadicPole num den t → inDyadicPole num den (t + 1) := by
  intro ⟨k, hk⟩
  refine ⟨2 * k, ?_⟩
  have hpow : Int.ofNat (2 ^ (t + 1)) = Int.ofNat (2 ^ t) * 2 := by
    rw [Nat.pow_succ]
    rfl
  rw [hpow]
  calc
    num * (Int.ofNat (2 ^ t) * 2) = (num * Int.ofNat (2 ^ t)) * 2 := by rw [Int.mul_assoc]
    _ = (k * den) * 2 := by rw [hk]
    _ = (2 * k) * den := by
      rw [Int.mul_comm (k * den) 2, ← Int.mul_assoc]

theorem sf062_pole_monotone_le (num den : Int) {t u : Nat} (hle : t ≤ u) :
    inDyadicPole num den t → inDyadicPole num den u := by
  induction hle with
  | refl => intro h; exact h
  | step _ ih => intro h; exact sf062_pole_monotone num den _ (ih h)

/-- Universal hypothesis `∀ t ≤ n, x ∉ S_t` collapses to `x ∉ S_n`. -/
theorem sf062_universal_iff_top (n : Nat) (num den : Int) :
    sf062UniversalHyp n num den ↔ ¬ inDyadicPole num den n := by
  constructor
  · intro h
    exact h n (Nat.le_refl n)
  · intro hn t hle ht
    exact hn (sf062_pole_monotone_le num den hle ht)

/-- Buggy existential hypothesis `∃ t ≤ n, x ∉ S_t` collapses to `x ∉ S_0`. -/
theorem sf062_existential_iff_zero (n : Nat) (num den : Int) :
    sf062ExistentialHyp n num den ↔ ¬ inDyadicPole num den 0 := by
  constructor
  · intro ⟨t, _, ht⟩ h0
    exact ht (sf062_pole_monotone_le num den (Nat.zero_le t) h0)
  · intro h0
    exact ⟨0, Nat.zero_le n, h0⟩

/-- Concrete separating witness `x = π / 2` (`num = 1, den = 2`) for every `n ≥ 1`:
    satisfies buggy `∃ t ≤ n` (via `t = 0`), violates faithful `∀ t ≤ n` (at `t = 1, k = 1`). -/
theorem sf062_witness_pi_over_2_separates (n : Nat) (hn : 0 < n) :
    sf062ExistentialHyp n 1 2 ∧ ¬ sf062UniversalHyp n 1 2 := by
  constructor
  · refine ⟨0, Nat.zero_le n, ?_⟩
    intro ⟨k, hk⟩
    have h1 : (1 : Int) * Int.ofNat (2 ^ 0) = 1 := rfl
    rw [h1] at hk
    omega
  · intro hall
    have h1 : ¬ inDyadicPole 1 2 1 := hall 1 hn
    apply h1
    exact ⟨1, rfl⟩

/-! ### 2. sf-075: IMO 2001 P6 Domain/Ordering Equivalence & Positivity Necessity -/

def sf075SeparateHyp (a b c d : Int) : Prop :=
  (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d) ∧ d < c ∧ c < b ∧ b < a

def sf075ChainHyp (a b c d : Int) : Prop :=
  0 < d ∧ d < c ∧ c < b ∧ b < a

/-- Separate positivity + pairwise inequalities are logically identical to the compact chain `0 < d < c < b < a`. -/
theorem sf075_separate_iff_chain (a b c d : Int) :
    sf075SeparateHyp a b c d ↔ sf075ChainHyp a b c d := by
  unfold sf075SeparateHyp sf075ChainHyp
  constructor <;> intro h <;> omega

/-- Every valid `sf-075` tuple has `a * b + c * d ≥ 14 > 0`, so `ℤ`-primality coincides with `ℕ`-primality. -/
theorem sf075_target_ge_14 (a b c d : Int) (h : sf075SeparateHyp a b c d) :
    14 ≤ a * b + c * d := by
  unfold sf075SeparateHyp at h
  have hd : 1 ≤ d := by omega
  have hc : 2 ≤ c := by omega
  have hb : 3 ≤ b := by omega
  have ha : 4 ≤ a := by omega
  have h1 : 12 ≤ a * b := by
    have h1a : 4 * 3 ≤ a * 3 := Int.mul_le_mul_of_nonneg_right ha (by decide)
    have h1b : a * 3 ≤ a * b := Int.mul_le_mul_of_nonneg_left hb (by omega)
    omega
  have h2 : 2 ≤ c * d := by
    have h2a : 2 * 1 ≤ c * 1 := Int.mul_le_mul_of_nonneg_right hc (by decide)
    have h2b : c * 1 ≤ c * d := Int.mul_le_mul_of_nonneg_left hd (by omega)
    omega
  omega

/-- Exact algebraic equivalence of the `sf-075` equation (IMO 2001 P6):
    `a*c + b*d = (b + d + a - c) * (b + d - a + c) ↔ a^2 - a*c + c^2 = b^2 + b*d + d^2`. -/
theorem sf075_equation_iff (a b c d : Int) :
    a * c + b * d = (b + d + a - c) * (b + d - a + c) ↔
    a * a - a * c + c * c = b * b + b * d + d * d := by
  have hexp :
      (b + d + a - c) * (b + d - a + c) =
      b * b + 2 * (b * d) + d * d - a * a + 2 * (a * c) - c * c := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    have hba : b * a = a * b := Int.mul_comm b a
    have hda : d * a = a * d := Int.mul_comm d a
    have hdb : d * b = b * d := Int.mul_comm d b
    have hcb : c * b = b * c := Int.mul_comm c b
    have hcd : c * d = d * c := Int.mul_comm c d
    have hca : c * a = a * c := Int.mul_comm c a
    omega
  rw [hexp]
  omega

/-- Concrete positive witness `(11, 9, 5, 1)`: satisfies `sf-075` over `Int`, yields composite `104 = 8 * 13`,
    and proves that `Nat` truncated subtraction `(9 + 1 - 11 + 5) = 5` breaks the equation (`64 ≠ 80`),
    confirming why `(a b c d : ℤ)` with `h₀` is the faithful encoding. (Finite concrete check via `decide`.) -/
theorem sf075_positive_witness_11_9_5_1 :
    sf075SeparateHyp 11 9 5 1 ∧
    ((11 : Int) * 5 + 9 * 1 = (9 + 1 + 11 - 5) * (9 + 1 - 11 + 5)) ∧
    ((11 : Nat) * 5 + 9 * 1 ≠ (9 + 1 + 11 - 5) * (9 + 1 - 11 + 5)) ∧
    ((11 : Int) * 9 + 5 * 1 = 8 * 13) := by
  unfold sf075SeparateHyp
  decide

/-- Dropping positivity `h₀` on `ℤ` breaks the theorem: `(3, 2, 1, -3)` satisfies `d < c < b < a` and `h₄`,
    yet `a * b + c * d = 3` (prime). (Finite concrete check via `decide`.) -/
theorem sf075_dropped_positivity_counterexample_3_2_1_neg3 :
    (-3 : Int) < 1 ∧ (1 : Int) < 2 ∧ (2 : Int) < 3 ∧
    ((3 : Int) * 1 + 2 * (-3) = (2 + (-3) + 3 - 1) * (2 + (-3) - 3 + 1)) ∧
    ((3 : Int) * 2 + 1 * (-3) = 3) := by
  decide

/-! ### 3. sf-063: Constant Mutation (`+ 6` -> `+ 3`) -/

/-- Universal polynomial identity for `sf-063`. -/
theorem sf063_identity (x y z : Int) :
    2 * (x * x * x + y * y * y + z * z * z) =
    (x + y + z) * ((x - y) * (x - y) + (y - z) * (y - z) + (z - x) * (z - x)) + 6 * (x * y * z) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  have hx3 : x * (x * x) = x * x * x := (Int.mul_assoc x x x).symm
  have hy3 : y * (y * y) = y * y * y := (Int.mul_assoc y y y).symm
  have hz3 : z * (z * z) = z * z * z := (Int.mul_assoc z z z).symm
  have hxy : y * x = x * y := Int.mul_comm y x
  have hxz : z * x = x * z := Int.mul_comm z x
  have hyz : z * y = y * z := Int.mul_comm z y
  have h1 : x * (x * y) = x * x * y := (Int.mul_assoc x x y).symm
  have h2 : x * (y * x) = x * x * y := by rw [hxy, Int.mul_assoc]
  have h3 : x * (y * y) = x * y * y := (Int.mul_assoc x y y).symm
  have h4 : x * (y * z) = x * y * z := (Int.mul_assoc x y z).symm
  have h5 : x * (z * y) = x * y * z := by rw [hyz, Int.mul_assoc]
  have h6 : x * (z * z) = x * z * z := (Int.mul_assoc x z z).symm
  have h7 : x * (z * x) = x * x * z := by rw [hxz, Int.mul_assoc]
  have h8 : x * (x * z) = x * x * z := (Int.mul_assoc x x z).symm
  have h9 : y * (x * x) = x * x * y := by rw [Int.mul_comm y (x * x)]
  have h10 : y * (x * y) = x * y * y := by rw [Int.mul_comm y (x * y)]
  have h11 : y * (y * x) = x * y * y := by rw [hxy, Int.mul_comm y (x * y)]
  have h12 : y * (y * z) = y * y * z := (Int.mul_assoc y y z).symm
  have h13 : y * (z * y) = y * y * z := by rw [hyz, Int.mul_assoc]
  have h14 : y * (z * z) = y * z * z := (Int.mul_assoc y z z).symm
  have h15 : y * (z * x) = x * y * z := by rw [hxz, Int.mul_comm y (x * z), Int.mul_assoc, Int.mul_comm z y, ← Int.mul_assoc]
  have h16 : y * (x * z) = x * y * z := by rw [Int.mul_comm y (x * z), Int.mul_assoc, Int.mul_comm z y, ← Int.mul_assoc]
  have h17 : z * (x * x) = x * x * z := by rw [Int.mul_comm z (x * x)]
  have h18 : z * (x * y) = x * y * z := by rw [Int.mul_comm z (x * y)]
  have h19 : z * (y * x) = x * y * z := by rw [hxy, Int.mul_comm z (x * y)]
  have h20 : z * (y * y) = y * y * z := by rw [Int.mul_comm z (y * y)]
  have h21 : z * (y * z) = y * z * z := by rw [Int.mul_comm z (y * z)]
  have h22 : z * (z * y) = y * z * z := by rw [hyz, Int.mul_comm z (y * z)]
  have h23 : z * (z * x) = x * z * z := by rw [hxz, Int.mul_comm z (x * z)]
  have h24 : z * (x * z) = x * z * z := by rw [Int.mul_comm z (x * z)]
  omega

theorem sf063_quad_even (x y z : Int) :
    (x - y) * (x - y) + (y - z) * (y - z) + (z - x) * (z - x) =
    2 * (x * x + y * y + z * z - x * y - y * z - z * x) := by
  simp only [Int.mul_add, Int.sub_mul, Int.mul_sub]
  have hxy : y * x = x * y := Int.mul_comm y x
  have hxz : z * x = x * z := Int.mul_comm z x
  have hyz : z * y = y * z := Int.mul_comm z y
  omega

/-- Universal proof of the corrected (`+ 6`) `sf-063` theorem for ALL `x y z : Int`. -/
theorem sf063_faithful_universal (x y z : Int)
    (h₀ : (x - y) * (x - y) + (y - z) * (y - z) + (z - x) * (z - x) = x * y * z) :
    (x + y + z + 6) ∣ (x * x * x + y * y * y + z * z * z) := by
  refine ⟨x * x + y * y + z * z - x * y - y * z - z * x, ?_⟩
  have hid := sf063_identity x y z
  have hev := sf063_quad_even x y z
  have hq : x * y * z = 2 * (x * x + y * y + z * z - x * y - y * z - z * x) := by
    rw [← h₀, hev]
  rw [h₀, hq] at hid
  have hrhs :
      (x + y + z) * (2 * (x * x + y * y + z * z - x * y - y * z - z * x)) +
      6 * (2 * (x * x + y * y + z * z - x * y - y * z - z * x)) =
      2 * ((x + y + z + 6) * (x * x + y * y + z * z - x * y - y * z - z * x)) := by
    simp only [Int.add_mul, Int.mul_add]
    have c1 : x * (2 * (x * x + y * y + z * z - x * y - y * z - z * x)) =
              2 * (x * (x * x + y * y + z * z - x * y - y * z - z * x)) := by
      rw [← Int.mul_assoc, Int.mul_comm x 2, Int.mul_assoc]
    have c2 : y * (2 * (x * x + y * y + z * z - x * y - y * z - z * x)) =
              2 * (y * (x * x + y * y + z * z - x * y - y * z - z * x)) := by
      rw [← Int.mul_assoc, Int.mul_comm y 2, Int.mul_assoc]
    have c3 : z * (2 * (x * x + y * y + z * z - x * y - y * z - z * x)) =
              2 * (z * (x * x + y * y + z * z - x * y - y * z - z * x)) := by
      rw [← Int.mul_assoc, Int.mul_comm z 2, Int.mul_assoc]
    omega
  omega

/-- Formal refutation of the buggy (`+ 3`) `sf-063` theorem via minimal positive witness `(1, 1, 2)`. -/
theorem sf063_buggy_refuted_1_1_2 :
    ¬ (∀ x y z : Int,
        (x - y) * (x - y) + (y - z) * (y - z) + (z - x) * (z - x) = x * y * z →
        (x + y + z + 3) ∣ (x * x * x + y * y * y + z * z * z)) := by
  intro hall
  have hdvd := hall 1 1 2 (by decide)
  rcases hdvd with ⟨q, hq⟩
  omega

/-! ### 4. sf-074: Exact `Finset.range n` Sum Faithfulness & `sf-053` Off-by-One Refutation -/

/-- Pure-Init recursive model of `∑ k ∈ Finset.range n, f k`. -/
def sumRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

/-- Pure-Init recursive model of `∑ i ∈ Finset.Icc 1 n, f i`. -/
def sumIcc1 : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumIcc1 n f + f (n + 1)

/-- Exact index-shift bijection between `Finset.range n` with `2*k + 3` and `Finset.Icc 1 n` with `2*i + 1`. -/
theorem sf074_range_eq_icc1 (n : Nat) :
    sumRange n (fun k => 2 * k + 3) = sumIcc1 n (fun i => 2 * i + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange, sumIcc1, ih]
    omega

/-- Universal closed-form proof on `Nat` (by induction, NOT `decide`). -/
theorem sf074_nat_closed_form (n : Nat) :
    sumRange n (fun k => 2 * k + 3) = n * n + 2 * n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange, ih]
    have hmul : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega
    omega

/-- Universal faithful `sf-074` theorem over `ℤ`: `↑(∑_{k=0}^{n-1} (2*k + 3)) = ↑(n + 1)^2 - 1`. -/
theorem sf074_faithful_int (n : Nat) :
    Int.ofNat (sumRange n (fun k => 2 * k + 3)) =
    Int.ofNat (n + 1) * Int.ofNat (n + 1) - 1 := by
  rw [sf074_nat_closed_form n]
  have hnat : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  have hcast : Int.ofNat ((n + 1) * (n + 1)) = Int.ofNat (n + 1) * Int.ofNat (n + 1) := rfl
  have hadd : Int.ofNat (n * n + 2 * n + 1) = Int.ofNat (n * n + 2 * n) + 1 := rfl
  rw [← hcast, hnat, hadd]
  omega

/-- Universal refutation of the off-by-one twin `sf-053` (`Finset.range (n + 1)`): fails for EVERY `n : Nat`. -/
theorem sf053_offbyone_refuted_all (n : Nat) :
    Int.ofNat (sumRange (n + 1) (fun k => 2 * k + 3)) ≠
    Int.ofNat (n + 1) * Int.ofNat (n + 1) - 1 := by
  simp only [sumRange]
  have hadd :
      Int.ofNat (sumRange n (fun k => 2 * k + 3) + (2 * n + 3)) =
      Int.ofNat (sumRange n (fun k => 2 * k + 3)) + Int.ofNat (2 * n + 3) := rfl
  have hterm : Int.ofNat (2 * n + 3) = Int.ofNat (2 * n) + 3 := rfl
  have hnn : (0 : Int) ≤ Int.ofNat (2 * n) := Int.natCast_nonneg (2 * n)
  rw [hadd, sf074_faithful_int n, hterm]
  omega

#print axioms sf062_witness_pi_over_2_separates
#print axioms sf075_separate_iff_chain
#print axioms sf075_target_ge_14
#print axioms sf075_equation_iff
#print axioms sf075_positive_witness_11_9_5_1
#print axioms sf075_dropped_positivity_counterexample_3_2_1_neg3
#print axioms sf063_faithful_universal
#print axioms sf063_buggy_refuted_1_1_2
#print axioms sf074_faithful_int
#print axioms sf053_offbyone_refuted_all

end StratEda9ddda1dUnifiedAudit
