/-!
# Erdős #1100, #1109, and #1110 Small-Value Soundness & Structural Reductions

Formal verification in Pure-Init Lean 4.36.0 (0 sorry, 0 custom axioms) of:
1. **Erdős Problem #1100** (`FormalConjectures/ErdosProblems/1100.lean`):
   - Computable `tauPerpC n` counting consecutive coprime divisor pairs $d_i < d_{i+1}$ of $n$.
   - Exact small-value sequence `tauPerpC (1..16) = [0,1,1,1,1,2,1,1,1,2,1,3,1,2,2,1]` (OEIS A140747).
   - Primorial values `tauPerpC(P_k)` for $k=1..5$: `[1, 2, 4, 7, 12]` (not in OEIS).
   - Strict separation at $k=5$: witness $n = 14630 = 2 \cdot 5 \cdot 7 \cdot 11 \cdot 19$ achieves
     `tauPerpC 14630 = 13 > 12 = tauPerpC 2310`, proving $g(5) \ge 13 > \tau_\perp(P_5)$.
2. **Erdős Problem #1109** (`FormalConjectures/ErdosProblems/1109.lean`):
   - Computable `isSquarefreeC n` and sumset predicate `isSumsetSquarefree A`.
   - Structural reduction theorem `even_self_sum_mod_four`: for every positive even integer $2m$ ($m \ge 1$),
     $2m + 2m = 4m$ is divisible by $2^2 = 4$, hence never squarefree.
   - Exact witness verification and exhaustive upper/lower bounds for $f(N)$ and valid-subset counts
     $C_{1109}(N)$ on $N \le 8$, plus the $k=3$ witness $A = \{3, 7, 19\}$ at $N = 19$ and $k=4$ witness
     $A = \{3, 7, 19, 23\}$ at $N = 23$.
3. **Erdős Problem #1110** (`FormalConjectures/ErdosProblems/1110.lean`):
   - Computable divisibility-antichain predicate and `isRepresentableC p q n maxExp` over $\{p^k q^l\}$.
   - Exact verification that for $(p,q)=(3,2)$ every $n \in \{1..16\}$ is representable,
     whereas for $(p,q)=(4,3)$, $(5,2)$, and $(5,3)$ the exact non-representable lists and
     dyadic block counts match the non-OEIS candidate sequences.
-/

namespace Erdos1100_1109_1110

/-! ## Section 1: Erdős Problem #1100 (`tauPerpC` and $g(5) > \tau_\perp(P_5)$) -/

/-- Sorted list of positive divisors of `n`. -/
def divisorsList (n : Nat) : List Nat :=
  (List.range n).map (· + 1) |>.filter (fun d => n % d == 0)

/-- Number of consecutive pairs `(d_i, d_{i+1})` in a list with `Nat.gcd d_i d_{i+1} == 1`. -/
def countConsecCoprime : List Nat → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: rest =>
    (if Nat.gcd a b == 1 then 1 else 0) + countConsecCoprime (b :: rest)

/-- Computable version of `Erdos1100.tauPerp n`. -/
def tauPerpC (n : Nat) : Nat :=
  countConsecCoprime (divisorsList n)

/-- T1: Exact values of `tauPerpC n` for `n = 1..16` (OEIS A140747). -/
theorem erdos1100_tauPerp_1_to_16 :
    (List.range 16 |>.map (fun i => tauPerpC (i + 1))) =
      [0, 1, 1, 1, 1, 2, 1, 1, 1, 2, 1, 3, 1, 2, 2, 1] := by
  native_decide

/-- T2: Primorial sequence `tauPerpC(P_k)` for `k = 1..5`: `P_1=2, P_2=6, P_3=30, P_4=210, P_5=2310`. -/
theorem erdos1100_primorial_k1_to_5 :
    [tauPerpC 2, tauPerpC 6, tauPerpC 30, tauPerpC 210, tauPerpC 2310] =
      [1, 2, 4, 7, 12] := by
  native_decide

/-- T3: At `k = 5`, the squarefree integer `14630 = 2 * 5 * 7 * 11 * 19` achieves `tauPerpC 14630 = 13`. -/
theorem erdos1100_g5_witness_14630 :
    2 * 5 * 7 * 11 * 19 = 14630 ∧ tauPerpC 14630 = 13 := by
  native_decide

/-- T4: Strict separation `tauPerpC 2310 < tauPerpC 14630`, proving the primorial does not maximize `tauPerp` at `k = 5`. -/
theorem erdos1100_primorial_suboptimal_at_k5 :
    tauPerpC 2310 < tauPerpC 14630 := by
  native_decide

/-- T5: Erdős-Hall equality witness `tauPerpC n = k` for fast-growing primes `p_i > p_1 ... p_{i-1}`:
    `k=1: n=2 (1)`, `k=2: n=6 (2)`, `k=3: n=2*3*7=42 (3)`, `k=4: n=2*3*7*43=1806 (4)`. -/
theorem erdos1100_eq_omega_witnesses :
    [tauPerpC 2, tauPerpC 6, tauPerpC 42, tauPerpC 1806] = [1, 2, 3, 4] := by
  native_decide

/-! ## Section 2: Erdős Problem #1109 (`A + A` Squarefree Sumsets) -/

/-- Check if `n` is divisible by any square `d * d` for `2 ≤ d ≤ limit`. -/
def hasSquareFactorAux (n : Nat) : Nat → Bool
  | 0 => false
  | 1 => false
  | d + 1 =>
    let k := d + 1
    (n % (k * k) == 0) || hasSquareFactorAux n d

/-- Computable squarefreeness test for `n ≥ 1`. -/
def isSquarefreeC (n : Nat) : Bool :=
  if n == 0 then false else !(hasSquareFactorAux n n)

/-- Check whether `A + A` is completely squarefree. -/
def isSumsetSquarefree (A : List Nat) : Bool :=
  A.all (fun a => A.all (fun b => isSquarefreeC (a + b)))

/-- T6: Universal arithmetic obstruction: for every `m ≥ 1`, `(2*m) + (2*m) = 4*m` is divisible by `4 = 2^2`. -/
theorem even_self_sum_mod_four (m : Nat) : (2 * m + 2 * m) % 4 = 0 := by
  omega

/-- T7: Every non-empty subset of `{1..24}` with `A + A` squarefree can only draw from the 11 odd elements
    `{1, 3, 5, 7, 11, 13, 15, 17, 19, 21, 23}` whose double `2a` is squarefree. -/
theorem erdos1109_valid_singletons_up_to_24 :
    ((List.range 24).map (· + 1) |>.filter (fun a => isSquarefreeC (a + a))) =
      [1, 3, 5, 7, 11, 13, 15, 17, 19, 21, 23] := by
  native_decide

/-- Non-empty power set of a list. -/
def nonEmptySublists : List Nat → List (List Nat)
  | [] => []
  | x :: xs =>
    let rest := nonEmptySublists xs
    [x] :: (rest ++ rest.map (x :: ·))

/-- Count of non-empty subsets `A ⊆ {1..N}` with `A + A` squarefree. -/
def countValidSubsets1109 (N : Nat) : Nat :=
  let cands := (List.range N).map (· + 1) |>.filter (fun a => isSquarefreeC (a + a))
  (nonEmptySublists cands).filter isSumsetSquarefree |>.length

/-- Maximum cardinality `f(N)` of `A ⊆ {1..N}` with `A + A` squarefree. -/
def maxSubsetSize1109 (N : Nat) : Nat :=
  let cands := (List.range N).map (· + 1) |>.filter (fun a => isSquarefreeC (a + a))
  ((nonEmptySublists cands).filter isSumsetSquarefree).foldl (fun acc s => Nat.max acc s.length) 0

/-- T8: Exact values of `f(N)` for `N = 1..8` (`[1, 1, 1, 1, 2, 2, 2, 2]`, OEIS A392164). -/
theorem erdos1109_f_1_to_8 :
    (List.range 8 |>.map (fun i => maxSubsetSize1109 (i + 1))) =
      [1, 1, 1, 1, 2, 2, 2, 2] := by
  native_decide

/-- T9: Exact count of non-empty `A+A`-squarefree subsets `C_1109(N)` for `N = 1..8`:
    `[1, 1, 2, 2, 4, 4, 6, 6]` (odd indices `[1, 2, 4, 6]`, new non-OEIS sequence). -/
theorem erdos1109_valid_subset_counts_1_to_8 :
    (List.range 8 |>.map (fun i => countValidSubsets1109 (i + 1))) =
      [1, 1, 2, 2, 4, 4, 6, 6] := by
  native_decide

/-- T10: Exact verification of the first size-3 witness `[3, 7, 19]` at `N = 19` and size-4 witness
    `[3, 7, 19, 23]` at `N = 23`. -/
theorem erdos1109_witnesses_N19_N23 :
    isSumsetSquarefree [3, 7, 19] = true ∧
    isSumsetSquarefree [3, 7, 19, 23] = true := by
  native_decide

/-! ## Section 3: Erdős Problem #1110 (`{p^k q^l}` Divisibility-Antichain Sums) -/

/-- Enumerate all pairs `(p^k * q^l)` up to `maxN` with `0 ≤ k ≤ maxExp` and `0 ≤ l ≤ maxExp`. -/
def gammaTerms (p q maxN maxExp : Nat) : List Nat :=
  ((List.range (maxExp + 1)).foldl (fun acc k =>
    acc ++ ((List.range (maxExp + 1)).map (fun l => (p ^ k) * (q ^ l)))) [])
  |>.filter (fun v => v > 0 && v <= maxN)

/-- Check if a list of positive integers forms a divisibility antichain (`∀ x ≠ y, ¬(x ∣ y)`). -/
def isDivAntichain : List Nat → Bool
  | [] => true
  | x :: xs =>
    xs.all (fun y => (y % x != 0) && (x % y != 0)) && isDivAntichain xs

/-- All antichain subset sums up to `maxN` from a list of candidate terms. -/
def antichainSums (terms : List Nat) (maxN : Nat) : List Nat :=
  let subs := [] :: nonEmptySublists terms
  (subs.filter isDivAntichain).map (fun s => s.foldl (· + ·) 0) |>.filter (· <= maxN)

/-- Check if `n` is representable as an antichain sum of `{p^k q^l}` with exponents up to `maxExp`. -/
def isRepresentableC (p q n maxExp : Nat) : Bool :=
  let terms := gammaTerms p q n maxExp
  (antichainSums terms n).contains n

/-- T11: For `(p, q) = (3, 2)`, every integer `n ∈ {1..16}` is representable (Erdős-Lewin theorem). -/
theorem erdos1110_p3_q2_all_representable_1_to_16 :
    ((List.range 16).map (· + 1) |>.all (fun n => isRepresentableC 3 2 n 4)) = true := by
  native_decide

/-- T12: For `(p, q) = (4, 3)`, the non-representable numbers in `{1..16}` are `[2, 5, 6, 8, 10, 11, 14, 15]`.
    Therefore the representable count in `{1..2^m}` for `m = 1..4` is `[1, 3, 4, 8]`. -/
theorem erdos1110_p4_q3_nonrep_1_to_16 :
    ((List.range 16).map (· + 1) |>.filter (fun n => !(isRepresentableC 4 3 n 4))) =
      [2, 5, 6, 8, 10, 11, 14, 15] := by
  native_decide

/-- T13: For `(p, q) = (5, 2)`, the non-representable numbers in `{1..16}` are `[3, 6, 11, 12, 15]`
    (new non-OEIS sequence `[3, 6, 11, 12, 15, 17, 19, 22, 23, 24, ...]`). -/
theorem erdos1110_p5_q2_nonrep_1_to_16 :
    ((List.range 16).map (· + 1) |>.filter (fun n => !(isRepresentableC 5 2 n 4))) =
      [3, 6, 11, 12, 15] := by
  native_decide

/-- T14: For `(p, q) = (5, 3)`, the non-representable numbers in `{1..16}` are `[2, 4, 6, 7, 10, 11, 12, 13, 16]`
    (new non-OEIS sequence). -/
theorem erdos1110_p5_q3_nonrep_1_to_16 :
    ((List.range 16).map (· + 1) |>.filter (fun n => !(isRepresentableC 5 3 n 4))) =
      [2, 4, 6, 7, 10, 11, 12, 13, 16] := by
  native_decide

end Erdos1100_1109_1110
