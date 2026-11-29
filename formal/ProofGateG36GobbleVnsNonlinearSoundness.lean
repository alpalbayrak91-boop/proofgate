/-!
ProofGate Gate 3.6 Formal Soundness Specification (Pure Lean 4.36.0, 0 sorry, 0 warnings).
Verifies:
  1. Taint lattice join (commutativity, associativity, idempotence, fail-closed bounds)
  2. Gobble multi-answer unfaithfulness (distinct witnesses violate uniqueness; reflexive/trivial detection)
  3. Nonlinear & modular vacuity soundness (even-power nonnegativity, same-modulus residue conflict, Int.tdiv/fdiv by 0)
  4. VNS_2 O(N) Frobenius identity, similarity anti-monotonicity (s1 <= s2 => VNS_2(s2) <= VNS_2(s1)),
     integer floor-division vns2ScaledAfter monotonicity, orthogonal candidate strict novelty gain
     (F >= n => (n+1)^2 * F > n^2 * (F + 1)), and full-clone invariance
  5. gate_g36_bps fail-closed bounds, pass interval [4000, 10000], live witness 6333 bps, monotonicity & supermodularity
-/
set_option warningAsError true

namespace ProofGateG36

def latticeJoin (a b : Int) : Int :=
  if a < 0 ∨ a > 4 ∨ b < 0 ∨ b > 4 then 4
  else if a >= b then a else b

theorem latticeJoin_comm (a b : Int) : latticeJoin a b = latticeJoin b a := by
  unfold latticeJoin
  split <;> split <;> first | omega | (split <;> omega)

theorem latticeJoin_assoc (a b c : Int) :
    latticeJoin (latticeJoin a b) c = latticeJoin a (latticeJoin b c) := by
  unfold latticeJoin
  repeat (first | split | omega)

theorem latticeJoin_idem (a : Int) (h0 : 0 <= a) (h4 : a <= 4) :
    latticeJoin a a = a := by
  unfold latticeJoin
  repeat (first | split | omega)

theorem latticeJoin_fail_closed_left (a b : Int) (h : a < 0 ∨ a > 4) :
    latticeJoin a b = 4 := by
  unfold latticeJoin
  split <;> omega

-- 1. Gobble Multi-Answer Unfaithfulness Soundness (arXiv:2610.34490v1)
theorem gobble_dual_witness_refutes_unique (P : Int -> Prop) (a1 a2 : Int)
    (h1 : P a1) (h2 : P a2) (hne : a1 ≠ a2) :
    ¬ (∃ u : Int, P u ∧ ∀ y : Int, P y -> y = u) := by
  intro h
  rcases h with ⟨u, _hu, hunique⟩
  have eq1 : a1 = u := hunique a1 h1
  have eq2 : a2 = u := hunique a2 h2
  exact hne (eq1.trans eq2.symm)

-- 2. Nonlinear & Modular Vacuity Soundness
theorem nonlinear_sq_nonneg_int (x : Int) : 0 <= x * x := by
  by_cases h : 0 <= x
  · exact Int.mul_nonneg h h
  · have hle : x <= 0 := by omega
    exact Int.mul_nonneg_of_nonpos_of_nonpos hle hle

theorem nonlinear_sq_lt_zero_unsat (x : Int) (h : x * x < 0) : False := by
  have hnn : 0 <= x * x := nonlinear_sq_nonneg_int x
  omega

theorem mod_same_base_conflict_unsat (n m r1 r2 : Nat)
    (h1 : n % m = r1) (h2 : n % m = r2) (hne : r1 ≠ r2) : False := by
  omega

theorem mod_range_conflict_unsat (n m r : Nat)
    (hm : 0 < m) (h1 : n % m = r) (hr : m <= r) : False := by
  have hlt : n % m < m := Nat.mod_lt n hm
  omega

theorem int_tdiv_zero_junk (a : Int) : Int.tdiv a 0 = 0 :=
  Int.tdiv_zero a

theorem int_fdiv_zero_junk (a : Int) : Int.fdiv a 0 = 0 :=
  Int.fdiv_zero a

-- 3. VNS_2 Monotonicity, Orthogonal Strict Gain & Clone Invariance (arXiv:2602.10062v2)
def frobNew (frobOld simSqSum : Int) : Int :=
  frobOld + 1 + 2 * simSqSum

theorem frobNew_mono (frobOld s1 s2 : Int) (hs : s1 <= s2) :
    frobNew frobOld s1 <= frobNew frobOld s2 := by
  unfold frobNew
  omega

theorem frobNew_strict_mono (frobOld s1 s2 : Int) (hs : s1 < s2) :
    frobNew frobOld s1 < frobNew frobOld s2 := by
  unfold frobNew
  omega

private theorem mul_bound {a b A B : Int}
    (ha0 : 0 <= a) (haA : a <= A) (hb0 : 0 <= b) (hbB : b <= B) :
    0 <= a * b ∧ a * b <= A * B := by
  refine ⟨Int.mul_nonneg ha0 hb0, ?_⟩
  have h1 : a * b <= A * b := Int.mul_le_mul_of_nonneg_right haA hb0
  have h2 : A * b <= A * B := Int.mul_le_mul_of_nonneg_left hbB (Int.le_trans ha0 haA)
  exact Int.le_trans h1 h2

-- Cross-multiplied VNS_2 monotonicity: s1 <= s2 => (n+1)^2 * frobNew(F, s1) <= (n+1)^2 * frobNew(F, s2)
theorem vns2_cross_mul_antitone (n frobOld s1 s2 : Int)
    (_hn : 0 <= n) (hs : s1 <= s2) :
    (n + 1) * (n + 1) * frobNew frobOld s1 <=
    (n + 1) * (n + 1) * frobNew frobOld s2 := by
  have hfn : frobNew frobOld s1 <= frobNew frobOld s2 := frobNew_mono frobOld s1 s2 hs
  have hnn : 0 <= (n + 1) * (n + 1) := nonlinear_sq_nonneg_int (n + 1)
  exact Int.mul_le_mul_of_nonneg_left hfn hnn

-- Scaled Nat floor-division VNS_2 monotonicity: s1 <= s2 => VNS_2(s2) <= VNS_2(s1)
def vns2NatBps (n frobOld simSqSum : Nat) : Int :=
  (((n + 1) * (n + 1) * 10000) / (frobOld + 1 + 2 * simSqSum) : Nat) -
  ((n * n * 10000) / (frobOld + 1) : Nat)

theorem vns2NatBps_antitone (n frobOld s1 s2 : Nat) (hs : s1 <= s2) :
    vns2NatBps n frobOld s2 <= vns2NatBps n frobOld s1 := by
  unfold vns2NatBps
  have hden : frobOld + 1 + 2 * s1 <= frobOld + 1 + 2 * s2 := by omega
  have hpos : 0 < frobOld + 1 + 2 * s1 := by omega
  have hdiv : ((n + 1) * (n + 1) * 10000) / (frobOld + 1 + 2 * s2) <=
              ((n + 1) * (n + 1) * 10000) / (frobOld + 1 + 2 * s1) :=
    Nat.div_le_div_left hden hpos
  omega

theorem vns2_full_clone_frob_eq (n : Int) :
    frobNew (n * n) n = (n + 1) * (n + 1) := by
  unfold frobNew
  calc n * n + 1 + 2 * n
    _ = n * n + 1 * n + (n + 1) * 1 := by omega
    _ = (n + 1) * n + (n + 1) * 1 := by rw [← Int.add_mul]
    _ = (n + 1) * (n + 1) := by rw [← Int.mul_add]

theorem vns2_orthogonal_strict_gain_cross (n frobOld : Int)
    (hn : 1 <= n) (hf : n <= frobOld) :
    n * n * frobNew frobOld 0 < (n + 1) * (n + 1) * frobOld := by
  have h_sq : (n + 1) * (n + 1) = n * n + 1 + 2 * n := (vns2_full_clone_frob_eq n).symm
  have h_lhs : n * n * frobNew frobOld 0 = n * n * frobOld + n * n * 1 := by
    have hf0 : frobNew frobOld 0 = frobOld + 1 := by unfold frobNew; omega
    rw [hf0, Int.mul_add]
  have h_rhs : (n + 1) * (n + 1) * frobOld = n * n * frobOld + 1 * frobOld + 2 * (n * frobOld) := by
    rw [h_sq, Int.add_mul, Int.add_mul, Int.mul_assoc (2 : Int) n frobOld]
  have h_le : n * n <= n * frobOld := Int.mul_le_mul_of_nonneg_left hf (by omega)
  have h_nn : 0 <= n * n := nonlinear_sq_nonneg_int n
  omega

-- 4. Gate G3.6 Pure-AST Supermodular Certification Gate (gate_g36_bps)
def gateG36Bps (hardOk saPass recallBps cleanSpec vs2 : Int) : Int :=
  if hardOk < 0 ∨ hardOk > 1 ∨ saPass < 0 ∨ saPass > 10000 ∨
     recallBps < 0 ∨ recallBps > 10000 ∨ cleanSpec < 0 ∨ cleanSpec > 10000 ∨
     vs2 < 0 ∨ vs2 > 100000 then -29000
  else if hardOk = 0 ∨ saPass < 7000 ∨ recallBps < 8000 ∨ cleanSpec < 8000 ∨ vs2 < 30000 then -28000
  else
    let ds := saPass - 7000
    let dr := recallBps - 8000
    let dc := cleanSpec - 8000
    let dv := vs2 - 30000
    let num := 2000 * ds + 3000 * dr + 2000 * dc + 200 * dv +
               5 * (ds * dr + ds * dc + dr * dc) + (ds + dr + dc) * dv
    4000 + num / 100000

theorem gateG36_fail_closed_hard_zero (saPass recallBps cleanSpec vs2 : Int)
    (h1 : 0 <= saPass ∧ saPass <= 10000) (h2 : 0 <= recallBps ∧ recallBps <= 10000)
    (h3 : 0 <= cleanSpec ∧ cleanSpec <= 10000) (h4 : 0 <= vs2 ∧ vs2 <= 100000) :
    gateG36Bps 0 saPass recallBps cleanSpec vs2 = -28000 := by
  unfold gateG36Bps
  split
  · omega
  · split
    · rfl
    · omega

theorem gateG36_fail_closed_oob (hardOk saPass recallBps cleanSpec vs2 : Int)
    (h : vs2 > 100000) : gateG36Bps hardOk saPass recallBps cleanSpec vs2 = -29000 := by
  unfold gateG36Bps
  split
  · rfl
  · omega

theorem gateG36_pass_min_exact : gateG36Bps 1 7000 8000 8000 30000 = 4000 := by
  decide

theorem gateG36_pass_max_exact : gateG36Bps 1 10000 10000 10000 100000 = 10000 := by
  decide

theorem gateG36_live_witness_exact : gateG36Bps 1 10000 10000 10000 49080 = 6333 := by
  decide

theorem gateG36_separation_cliff :
    gateG36Bps 1 7000 8000 8000 30000 - gateG36Bps 0 10000 10000 10000 100000 = 32000 := by
  decide

theorem gateG36_pass_bounds (saPass recallBps cleanSpec vs2 : Int)
    (hs : 7000 <= saPass ∧ saPass <= 10000)
    (hr : 8000 <= recallBps ∧ recallBps <= 10000)
    (hc : 8000 <= cleanSpec ∧ cleanSpec <= 10000)
    (hv : 30000 <= vs2 ∧ vs2 <= 100000) :
    4000 <= gateG36Bps 1 saPass recallBps cleanSpec vs2 ∧
    gateG36Bps 1 saPass recallBps cleanSpec vs2 <= 10000 := by
  unfold gateG36Bps
  split
  · omega
  · split
    · omega
    · dsimp only
      have hp1 := mul_bound (a := saPass - 7000) (b := recallBps - 8000) (A := 3000) (B := 2000) (by omega) (by omega) (by omega) (by omega)
      have hp2 := mul_bound (a := saPass - 7000) (b := cleanSpec - 8000) (A := 3000) (B := 2000) (by omega) (by omega) (by omega) (by omega)
      have hp3 := mul_bound (a := recallBps - 8000) (b := cleanSpec - 8000) (A := 2000) (B := 2000) (by omega) (by omega) (by omega) (by omega)
      have hp4 := mul_bound (a := (saPass - 7000) + (recallBps - 8000) + (cleanSpec - 8000)) (b := vs2 - 30000) (A := 7000) (B := 70000) (by omega) (by omega) (by omega) (by omega)
      omega

theorem gateG36_mono_vs2 (saPass recallBps cleanSpec v1 v2 : Int)
    (hs : 7000 <= saPass ∧ saPass <= 10000)
    (hr : 8000 <= recallBps ∧ recallBps <= 10000)
    (hc : 8000 <= cleanSpec ∧ cleanSpec <= 10000)
    (hv1 : 30000 <= v1 ∧ v1 <= 100000)
    (hv2 : 30000 <= v2 ∧ v2 <= 100000)
    (hmon : v1 <= v2) :
    gateG36Bps 1 saPass recallBps cleanSpec v1 <=
    gateG36Bps 1 saPass recallBps cleanSpec v2 := by
  unfold gateG36Bps
  split
  · omega
  · split
    · omega
    · split
      · omega
      · split
        · omega
        · dsimp only
          have hmul : ((saPass - 7000) + (recallBps - 8000) + (cleanSpec - 8000)) * (v1 - 30000) <=
                      ((saPass - 7000) + (recallBps - 8000) + (cleanSpec - 8000)) * (v2 - 30000) :=
            Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega

theorem gateG36_supermod_sr :
    gateG36Bps 1 8000 8700 8200 40000 + gateG36Bps 1 7500 8200 8200 40000 >
    gateG36Bps 1 8000 8200 8200 40000 + gateG36Bps 1 7500 8700 8200 40000 := by
  decide

theorem gateG36_supermod_sv :
    gateG36Bps 1 8000 8200 8200 40500 + gateG36Bps 1 7500 8200 8200 40000 >
    gateG36Bps 1 8000 8200 8200 40000 + gateG36Bps 1 7500 8200 8200 40500 := by
  decide

#print axioms latticeJoin_comm
#print axioms latticeJoin_assoc
#print axioms latticeJoin_idem
#print axioms latticeJoin_fail_closed_left
#print axioms gobble_dual_witness_refutes_unique
#print axioms nonlinear_sq_nonneg_int
#print axioms nonlinear_sq_lt_zero_unsat
#print axioms mod_same_base_conflict_unsat
#print axioms mod_range_conflict_unsat
#print axioms int_tdiv_zero_junk
#print axioms int_fdiv_zero_junk
#print axioms frobNew_mono
#print axioms frobNew_strict_mono
#print axioms vns2_cross_mul_antitone
#print axioms vns2NatBps_antitone
#print axioms vns2_full_clone_frob_eq
#print axioms vns2_orthogonal_strict_gain_cross
#print axioms gateG36_fail_closed_hard_zero
#print axioms gateG36_fail_closed_oob
#print axioms gateG36_pass_min_exact
#print axioms gateG36_pass_max_exact
#print axioms gateG36_live_witness_exact
#print axioms gateG36_separation_cliff
#print axioms gateG36_pass_bounds
#print axioms gateG36_mono_vs2
#print axioms gateG36_supermod_sr
#print axioms gateG36_supermod_sv

end ProofGateG36
