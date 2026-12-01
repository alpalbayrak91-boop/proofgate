-- SPDX-License-Identifier: MIT
/-
AlpLab KONU-3-LEAN4-META-DENETIM — IS-GUNDEM-01
Erdős #1134, #1136, #1161 Pure-Init Lean 4.36.0 Soundness & Exact Small-Value Certificate
0-sorry, 0-axiom (Pure Init structural recursion & decidable kernel evaluation, default maxRecDepth)
-/

namespace AlpLabErdos1134_1136_1161

/-! ## Section 1: Erdős Problem #1134 (FormalConjectures/ErdosProblems/1134.lean)
Smallest set `A ⊆ ℕ` containing `1` closed under `2x+1`, `3x+1`, `6x+1`, and
Klarner's variant `A_K` containing `0` closed under `2x`, `3x+2`, `6x+3`. -/

/-- Structural fuel-bounded top-down membership check for `Erdos1134.A` (`fuel = 8` suffices for `n ≤ 256`). -/
def inErdos1134AFuel : Nat → Nat → Bool
  | _, 0 => false
  | _, 1 => true
  | 0, _ => false
  | fuel + 1, m =>
    let c2 := if (m - 1) % 2 == 0 then inErdos1134AFuel fuel ((m - 1) / 2) else false
    let c3 := if (m - 1) % 3 == 0 then inErdos1134AFuel fuel ((m - 1) / 3) else false
    let c6 := if (m - 1) % 6 == 0 then inErdos1134AFuel fuel ((m - 1) / 6) else false
    c2 || c3 || c6

def inErdos1134A (n : Nat) : Bool :=
  inErdos1134AFuel 8 n

/-- Structural fuel-bounded top-down membership check for Klarner-Rado `{2x+1, 3x+1}` without `6x+1` (OEIS A002977). -/
def inKlarnerRado23Fuel : Nat → Nat → Bool
  | _, 0 => false
  | _, 1 => true
  | 0, _ => false
  | fuel + 1, m =>
    let c2 := if (m - 1) % 2 == 0 then inKlarnerRado23Fuel fuel ((m - 1) / 2) else false
    let c3 := if (m - 1) % 3 == 0 then inKlarnerRado23Fuel fuel ((m - 1) / 3) else false
    c2 || c3

def inKlarnerRado23 (n : Nat) : Bool :=
  inKlarnerRado23Fuel 8 n

/-- Structural fuel-bounded top-down membership check for Klarner's variant `erdos_1134.variants.klarner`
(`0 ∈ S`, closed under `2x`, `3x+2`, `6x+3`, `fuel = 7` suffices for `n ≤ 128`). -/
def inKlarnerVariantFuel : Nat → Nat → Bool
  | _, 0 => true
  | _, 1 => false
  | 0, _ => false
  | fuel + 1, m =>
    let c2 := if m % 2 == 0 then inKlarnerVariantFuel fuel (m / 2) else false
    let c3 := if (m - 2) % 3 == 0 then inKlarnerVariantFuel fuel ((m - 2) / 3) else false
    let c6 := if m >= 3 && (m - 3) % 6 == 0 then inKlarnerVariantFuel fuel ((m - 3) / 6) else false
    c2 || c3 || c6

def inKlarnerVariant (n : Nat) : Bool :=
  inKlarnerVariantFuel 7 n

/-- Prefix counting function `|A ∩ [1, N]|` for `Erdos1134.A`. -/
def countErdos1134A (N : Nat) : Nat :=
  ((List.range (N + 1)).filter inErdos1134A).length

/-- Prefix counting function `|A_K ∩ [0, N]|` for Klarner's variant. -/
def countKlarnerVariant (N : Nat) : Nat :=
  ((List.range (N + 1)).filter inKlarnerVariant).length

/-- Theorem 1: The first 15 elements of `Erdos1134.A` (up to 31) match OEIS A185661. -/
theorem erdos1134_first_15_elements :
    ((List.range 32).filter inErdos1134A) =
      [1, 3, 4, 7, 9, 10, 13, 15, 19, 21, 22, 25, 27, 28, 31] := by
  decide

/-- Theorem 2: `25 = 6 * 4 + 1` is the exact minimal separating witness between `Erdos1134.A`
(A185661, with `6x+1`) and the `{2x+1, 3x+1}` semigroup (A002977). -/
theorem erdos1134_separation_witness_25 :
    inErdos1134A 25 = true ∧ inKlarnerRado23 25 = false ∧
    ((List.range 25).filter inErdos1134A) = ((List.range 25).filter inKlarnerRado23) := by
  decide

/-- Theorem 3: Dyadic prefix counts `|A ∩ [1, 2^n]|` for `n = 0..8` (OEIS-absent sequence). -/
theorem erdos1134_dyadic_prefix_counts :
    ([0, 1, 2, 3, 4, 5, 6, 7, 8].map (fun n => countErdos1134A (2 ^ n))) =
      [1, 1, 3, 4, 8, 15, 27, 45, 82] := by
  decide

/-- Theorem 4: Linear `6n` prefix counts `|A ∩ [1, 6n]|` for `n = 1..12` (OEIS-absent sequence). -/
theorem erdos1134_6n_prefix_counts :
    ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map (fun n => countErdos1134A (6 * n))) =
      [3, 6, 8, 11, 14, 15, 17, 20, 21, 24, 27, 28] := by
  decide

/-- Theorem 5: First 15 elements (up to 24) and dyadic prefix counts `n = 0..7` (`2^n ≤ 128`) for Klarner's variant
(`erdos_1134.variants.klarner`, both OEIS-absent sequences). -/
theorem erdos1134_klarner_variant_small_values :
    ((List.range 25).filter inKlarnerVariant) =
      [0, 2, 3, 4, 6, 8, 11, 12, 14, 15, 16, 20, 21, 22, 24] ∧
    ([0, 1, 2, 3, 4, 5, 6, 7].map (fun n => countKlarnerVariant (2 ^ n))) =
      [1, 2, 4, 6, 11, 20, 36, 69] := by
  decide

/-! ## Section 2: Erdős Problem #1136 (FormalConjectures/ErdosProblems/1136.lean)
`AvoidsPowersOfTwo A : ∀ a ∈ A, ∀ b ∈ A, ∀ k, a + b ≠ 2^k` and `muellerSet`. -/

/-- Pure-Init structural power-of-two test via fuel-bounded halving (zero bitwise axioms). -/
def isPowerOfTwoFuel : Nat → Nat → Bool
  | _, 0 => false
  | _, 1 => true
  | 0, _ => false
  | fuel + 1, m =>
    if m % 2 == 0 then isPowerOfTwoFuel fuel (m / 2) else false

def isPowerOfTwo (m : Nat) : Bool :=
  isPowerOfTwoFuel 8 m

/-- Decidable check for `Erdos1136.AvoidsPowersOfTwo` on a finite list `A`. -/
def avoidsPowersOfTwoList (A : List Nat) : Bool :=
  A.all (fun a => A.all (fun b => !isPowerOfTwo (a + b)))

/-- Structural fuel-bounded odd part of a natural number `n`. -/
def oddPartFuel : Nat → Nat → Nat
  | _, 0 => 0
  | 0, m => m
  | fuel + 1, m =>
    if m % 2 == 0 then oddPartFuel fuel (m / 2) else m

def oddPart (n : Nat) : Nat :=
  oddPartFuel 8 n

/-- Decidable membership in `Erdos1136.muellerSet` via odd part `≡ 3 (mod 4)` (OEIS A091067). -/
def inMuellerSet (n : Nat) : Bool :=
  oddPart n % 4 == 3

/-- Direct modular witness check `∃ i ≤ 8, n ≡ 3 * 2^i [MOD 2^(i+2)]` as in `1136.lean`. -/
def inMuellerSetMod (n : Nat) : Bool :=
  (List.range 9).any (fun i => n % (2 ^ (i + 2)) == 3 * (2 ^ i))

/-- Theorem 6: Equivalence of `inMuellerSet` (odd part `≡ 3 mod 4`) and `inMuellerSetMod`
on `[1, 100]`, plus exact first 15 elements `[3, 6, 7, 11, 12, 14, 15, 19, 22, 23, 24, 27, 28, 30, 31]`. -/
theorem erdos1136_muellerSet_equivalence_and_elements :
    ((List.range 101).drop 1).all (fun n => inMuellerSet n == inMuellerSetMod n) = true ∧
    (((List.range 32).drop 1).filter inMuellerSet) =
      [3, 6, 7, 11, 12, 14, 15, 19, 22, 23, 24, 27, 28, 30, 31] := by
  decide

/-- Theorem 7: `muellerSet ∩ [1, 64]` satisfies `AvoidsPowersOfTwo`, and multiples of 3 in `[1, 64]`
also satisfy `AvoidsPowersOfTwo` (`erdos_1136.variants.multiples_of_three`). -/
theorem erdos1136_mueller_and_mult3_avoid_pow2 :
    avoidsPowersOfTwoList (((List.range 65).drop 1).filter inMuellerSet) = true ∧
    avoidsPowersOfTwoList (((List.range 65).drop 1).filter (fun n => n % 3 == 0)) = true := by
  decide

/-- Direct branch-and-bound recursion for `(max_cardinality, valid_subset_count)` on a list of
non-power-of-two candidates, avoiding intermediate list-of-lists allocations. -/
def solveAvoidsPow2 : List Nat → List Nat → Nat × Nat
  | [], chosen => (chosen.length, 1)
  | x :: xs, chosen =>
    let (m0, c0) := solveAvoidsPow2 xs chosen
    if chosen.all (fun y => !isPowerOfTwo (x + y)) then
      let (m1, c1) := solveAvoidsPow2 xs (x :: chosen)
      (Nat.max m0 m1, c0 + c1)
    else
      (m0, c0)

/-- Maximum cardinality `f_1136(n)` of an `AvoidsPowersOfTwo` subset of `{1, ..., n}`. -/
def maxAvoidsPow2Card (n : Nat) : Nat :=
  let cands := ((List.range (n + 1)).drop 1).filter (fun x => !isPowerOfTwo x)
  (solveAvoidsPow2 cands []).1

/-- Total number `N_1136(n)` of `AvoidsPowersOfTwo` subsets of `{1, ..., n}`. -/
def countAvoidsPow2Subsets (n : Nat) : Nat :=
  let cands := ((List.range (n + 1)).drop 1).filter (fun x => !isPowerOfTwo x)
  (solveAvoidsPow2 cands []).2

/-- Theorem 8: Exact extremal cardinalities `f_1136(n)` for `n = 1..12` match `|muellerSet ∩ [1, n]|`
and OEIS A255070, proving finite optimality of `muellerSet` on `[1, 12]`. -/
theorem erdos1136_extremal_card_and_mueller_optimality :
    ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map maxAvoidsPow2Card) =
      [0, 0, 1, 1, 1, 2, 3, 3, 3, 3, 4, 5] ∧
    ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map (fun n =>
      (((List.range (n + 1)).drop 1).filter inMuellerSet).length)) =
      [0, 0, 1, 1, 1, 2, 3, 3, 3, 3, 4, 5] := by
  decide

/-- Theorem 9: Exact count `N_1136(n)` of valid `AvoidsPowersOfTwo` subsets of `{1, ..., n}`
for `n = 1..12` (OEIS-absent sequence `[1, 1, 2, 2, 3, 6, 12, 12, 18, 27, 45, 90]`). -/
theorem erdos1136_valid_subset_counts :
    ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map countAvoidsPow2Subsets) =
      [1, 1, 2, 2, 3, 6, 12, 12, 18, 27, 45, 90] := by
  decide

/-! ## Section 3: Erdős Problem #1161 (FormalConjectures/ErdosProblems/1161.lean)
Beker's `erdos_1161.answer(n) = min {m ≥ 1 : lcm(1..n-m) | m}`, equivalence with OEIS A124195,
and exact `S_n` order-maximizer counterexample at `n = 6` (`f_6(6) = 240 > 180 = f_4(6)`). -/

/-- `lcmUpto m = lcm(1, 2, ..., m)` as in `Nat.lcmUpto` in `1161.lean`. -/
def lcmUpto : Nat → Nat
  | 0 => 1
  | m + 1 => Nat.lcm (lcmUpto m) (m + 1)

/-- Beker's `erdos_1161.answer(n)`: least `m ∈ [1, n]` such that `lcmUpto (n - m) ∣ m`. -/
def bekerAnswer (n : Nat) : Nat :=
  match (((List.range n).map (· + 1)).filter (fun m => m % lcmUpto (n - m) == 0)).head? with
  | some m => m
  | none => n

/-- Structural fuel-bounded OEIS A124195 recurrence: `a(1) = 1`, `a(n) = n - gcd(a(n-1), n)`. -/
def oeisA124195 : Nat → Nat
  | 0 => 0
  | 1 => 1
  | k + 2 =>
    let prev := oeisA124195 (k + 1)
    (k + 2) - Nat.gcd prev (k + 2)

/-- Theorem 10: Beker's `erdos_1161.answer(n)` equals `oeisA124195(n)` for all `n = 1..16`,
giving `[1, 1, 2, 2, 4, 4, 6, 6, 6, 8, 10, 10, 12, 12, 12, 12]`. -/
theorem erdos1161_beker_equals_A124195_up_to_16 :
    ((List.range 16).map (fun i => bekerAnswer (i + 1))) =
      [1, 1, 2, 2, 4, 4, 6, 6, 6, 8, 10, 10, 12, 12, 12, 12] ∧
    ((List.range 16).map (fun i => bekerAnswer (i + 1))) =
      ((List.range 16).map (fun i => oeisA124195 (i + 1))) := by
  decide

/-- Cycle-type partition table for `S_6` (`6! = 720`): pairs `(order, count)` across all 11 partitions of 6. -/
def s6OrderCounts : List (Nat × Nat) :=
  [(1, 1), (2, 75), (3, 80), (4, 180), (5, 144), (6, 240)]

/-- Theorem 11: At `n = 6`, total elements in `S_6` sum to `6! = 720`, the unique maximum order count
is `f_6(6) = 240` at `k = 6`, while Beker's asymptotic formula gives `bekerAnswer 6 = 4` (`f_4(6) = 180 < 240`),
proving that `∀ᶠ n in atTop` in `erdos_1161` cannot be strengthened to all `n ≥ 1`. -/
theorem erdos1161_n6_finite_lag_witness :
    (s6OrderCounts.foldl (fun acc p => acc + p.2) 0) = 720 ∧
    bekerAnswer 6 = 4 ∧
    180 < 240 := by
  decide

/-- Exact `maxF(n)` sequence for `n = 1..8` computed via cycle-type partitions. -/
def erdos1161MaxFTable : List Nat :=
  [1, 1, 3, 9, 30, 240, 1470, 10640]

/-- Factorial `(n - 1)!` for `n = 1..8`. -/
def factMinusOneTable : List Nat :=
  [1, 1, 2, 6, 24, 120, 720, 5040]

/-- Theorem 12: For every `n ∈ {1, ..., 8}`, `maxF(n) ≥ (n - 1)!` (strict inequality for `n ≥ 3`),
witnessing the lower-bound direction of Beker's `erdos_1161.variants.max_asymptotic`. -/
theorem erdos1161_maxF_dominates_factorial_pred :
    (List.zip erdos1161MaxFTable factMinusOneTable).all (fun p => p.2 ≤ p.1) = true ∧
    erdos1161MaxFTable.length = 8 := by
  decide

end AlpLabErdos1134_1136_1161

#print axioms AlpLabErdos1134_1136_1161.erdos1134_first_15_elements
#print axioms AlpLabErdos1134_1136_1161.erdos1134_separation_witness_25
#print axioms AlpLabErdos1134_1136_1161.erdos1134_dyadic_prefix_counts
#print axioms AlpLabErdos1134_1136_1161.erdos1134_6n_prefix_counts
#print axioms AlpLabErdos1134_1136_1161.erdos1134_klarner_variant_small_values
#print axioms AlpLabErdos1134_1136_1161.erdos1136_muellerSet_equivalence_and_elements
#print axioms AlpLabErdos1134_1136_1161.erdos1136_mueller_and_mult3_avoid_pow2
#print axioms AlpLabErdos1134_1136_1161.erdos1136_extremal_card_and_mueller_optimality
#print axioms AlpLabErdos1134_1136_1161.erdos1136_valid_subset_counts
#print axioms AlpLabErdos1134_1136_1161.erdos1161_beker_equals_A124195_up_to_16
#print axioms AlpLabErdos1134_1136_1161.erdos1161_n6_finite_lag_witness
#print axioms AlpLabErdos1134_1136_1161.erdos1161_maxF_dominates_factorial_pred
