set_option autoImplicit false

/-!
# Sharp Star Threshold: Universal Collatz-Wielandt (No Perron-Frobenius),
  Hypercube Bipartiteness, and MergedPaperAssembly Equality Classification

Sources:
- Zenodo 22143108 (Ruochen Ouyang, 2026-08-28, DOI 10.5281/zenodo.22143108):
  HypercubeStar/CWNoPerron.lean, HypercubeStar/MergedPaperAssembly.lean,
  HypercubeStar/Sharpness17Bridge.lean, HypercubeStar/CubeParitySign.lean
- arXiv:2406.01940v2 (Process-Driven Autoformalization in Lean 4)

Target package: HIBRIT-KESIF-202611300935-3A84DD (KONU-10-DISIPLINLERARASI-BILIM)

This pure-Init Lean 4 module closes the formal gaps left by finite-witness-only checks:
1. Universal Collatz-Wielandt upper bound without Perron-Frobenius (for ALL n > 0,
   ALL nonnegative integer matrices M, ALL positive certificates w, ALL rational
   cuts C/D, and ALL nonzero mixed-sign integer eigenpairs (x, mu_num/mu_den)).
2. Instantiation of the universal Collatz-Wielandt theorem on Ouyang's exceptional
   order-18 nonstar extremizer A_18 = K_2 box G_9 (D = 20, C = 81): EVERY
   nonnegative rational eigenvalue of A_18 satisfies mu^2 < (81/20)^2 < 17.
   (Finite adjacency/certificate checks on Fin 18 use kernel `decide` explicitly;
   the spectral implication is proved universally without `decide`.)
3. Universal bipartiteness of the d-dimensional hypercube Q_d for ALL d : Nat:
   every single-bit flip strictly inverts XOR parity.
4. Exact MergedPaperAssembly logical bridge (including BOTH the spectral upper
   bound AND the biconditional equality classification `rho = target <-> IsCubicalStar`)
   plus order-17 sharpness obstruction.
-/

namespace HypercubeStarCWNoperron

/-! ## 1. Finite Sums over Nat and Int (Pure Init) -/

def sumNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n f + f n

theorem sumNat_le_sumNat {n : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < n → f i ≤ g i) : sumNat n f ≤ sumNat n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
      have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
      have h2 := h m (Nat.lt_succ_self m)
      exact Nat.add_le_add h1 h2

theorem sumNat_mul_right (n : Nat) (f : Nat → Nat) (c : Nat) :
    sumNat n (fun i => f i * c) = sumNat n f * c := by
  induction n with
  | zero => simp [sumNat]
  | succ m ih =>
      simp only [sumNat, ih, Nat.add_mul]

theorem sumNat_mul_left (n : Nat) (c : Nat) (f : Nat → Nat) :
    sumNat n (fun i => c * f i) = c * sumNat n f := by
  induction n with
  | zero => simp [sumNat]
  | succ m ih =>
      simp only [sumNat, ih, Nat.mul_add]

theorem natAbs_sumInt_le (n : Nat) (f : Nat → Int) :
    (sumInt n f).natAbs ≤ sumNat n (fun i => (f i).natAbs) := by
  induction n with
  | zero => simp [sumInt, sumNat]
  | succ m ih =>
      simp only [sumInt, sumNat]
      exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_right ih _)

/-! ## 2. Universal Collatz-Wielandt Bound Without Perron-Frobenius (All n > 0) -/

/-- Cross-multiplied maximum ratio index: finds k < n maximizing |x k| / w k
    without division or floating-point arithmetic. -/
theorem exists_max_ratio (n : Nat) (hn : 0 < n) (x : Nat → Int) (w : Nat → Nat)
    (hw : ∀ i, i < n → 0 < w i) :
    ∃ k, k < n ∧ ∀ j, j < n → (x j).natAbs * w k ≤ (x k).natAbs * w j := by
  induction n with
  | zero => omega
  | succ m ih =>
      cases m with
      | zero =>
          refine ⟨0, by omega, ?_⟩
          intro j hj
          have hj0 : j = 0 := by omega
          subst hj0
          exact Nat.le_refl _
      | succ m' =>
          obtain ⟨k, hk, hmax⟩ := ih (by omega) (fun i hi => hw i (by omega))
          have hwk : 0 < w k := hw k (by omega)
          by_cases hcmp : (x (m' + 1)).natAbs * w k ≤ (x k).natAbs * w (m' + 1)
          · refine ⟨k, by omega, ?_⟩
            intro j hj
            by_cases hjm : j < m' + 1
            · exact hmax j hjm
            · have hjeq : j = m' + 1 := by omega
              subst hjeq
              exact hcmp
          · refine ⟨m' + 1, by omega, ?_⟩
            have hstrict : (x k).natAbs * w (m' + 1) ≤ (x (m' + 1)).natAbs * w k := by omega
            intro j hj
            by_cases hjm : j < m' + 1
            · have h1 : (x j).natAbs * w k ≤ (x k).natAbs * w j := hmax j hjm
              have h2 : (x j).natAbs * w k * w (m' + 1) ≤ (x k).natAbs * w j * w (m' + 1) :=
                Nat.mul_le_mul_right (w (m' + 1)) h1
              have h3 : (x k).natAbs * w (m' + 1) * w j ≤ (x (m' + 1)).natAbs * w k * w j :=
                Nat.mul_le_mul_right (w j) hstrict
              have h4 : (x j).natAbs * w (m' + 1) * w k ≤ (x (m' + 1)).natAbs * w j * w k := by
                have ha : (x j).natAbs * w (m' + 1) * w k = (x j).natAbs * w k * w (m' + 1) := by ac_rfl
                have hb : (x k).natAbs * w j * w (m' + 1) = (x k).natAbs * w (m' + 1) * w j := by ac_rfl
                have hc : (x (m' + 1)).natAbs * w k * w j = (x (m' + 1)).natAbs * w j * w k := by ac_rfl
                rw [ha, ← hc]
                exact Nat.le_trans h2 (hb ▸ h3)
              exact Nat.le_of_mul_le_mul_right h4 hwk
            · have hjeq : j = m' + 1 := by omega
              subst hjeq
              exact Nat.le_refl _

/-- Universal strict Collatz-Wielandt theorem (pure-Init analogue of
    Ouyang's `CWNoPerron.collatzWielandt_le_of_nonnegative_eigenpair`).
    Works for arbitrary mixed-sign nonzero eigenvectors x without Perron-Frobenius. -/
theorem collatzWielandt_strict_of_nonneg_eigenpair
    (n : Nat) (hn : 0 < n)
    (M : Nat → Nat → Nat) (w : Nat → Nat) (x : Nat → Int)
    (C D muNum muDen : Nat)
    (_hD : 0 < D) (hmuDen : 0 < muDen)
    (hw : ∀ i, i < n → 0 < w i)
    (hcert : ∀ i, i < n → D * sumNat n (fun j => M i j * w j) < C * w i)
    (heigen : ∀ i, i < n →
      (muDen : Int) * sumInt n (fun j => (M i j : Int) * x j) = (muNum : Int) * x i)
    (hnz : ∃ i, i < n ∧ x i ≠ 0) :
    D * muNum < C * muDen := by
  obtain ⟨k, hk, hmax⟩ := exists_max_ratio n hn x w hw
  obtain ⟨i0, hi0, hne⟩ := hnz
  have hwk : 0 < w k := hw k hk
  have hxi0 : 0 < (x i0).natAbs := Int.natAbs_pos.mpr hne
  have hxk_pos : 0 < (x k).natAbs := by
    have h1 : 0 < (x i0).natAbs * w k := Nat.mul_pos hxi0 hwk
    have h2 : (x i0).natAbs * w k ≤ (x k).natAbs * w i0 := hmax i0 hi0
    have h3 : 0 < (x k).natAbs * w i0 := Nat.lt_of_lt_of_le h1 h2
    exact Nat.pos_of_mul_pos_right h3
  have heig_abs : muNum * (x k).natAbs ≤
      muDen * sumNat n (fun j => M k j * (x j).natAbs) := by
    have h1 := congrArg Int.natAbs (heigen k hk)
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1
    rw [← h1]
    have h2 := natAbs_sumInt_le n (fun j => (M k j : Int) * x j)
    have h3 : sumNat n (fun j => ((M k j : Int) * x j).natAbs) =
        sumNat n (fun j => M k j * (x j).natAbs) := by
      have hfn : (fun j => ((M k j : Int) * x j).natAbs) = (fun j => M k j * (x j).natAbs) := by
        funext j
        rw [Int.natAbs_mul, Int.natAbs_natCast]
      rw [hfn]
    rw [h3] at h2
    exact Nat.mul_le_mul_left muDen h2
  have hstep1 : D * muNum * ((x k).natAbs * w k) ≤
      muDen * D * (sumNat n (fun j => M k j * (x j).natAbs) * w k) := by
    have hmul := Nat.mul_le_mul_left D heig_abs
    have hmul2 := Nat.mul_le_mul_right (w k) hmul
    have hl : D * (muNum * (x k).natAbs) * w k = D * muNum * ((x k).natAbs * w k) := by ac_rfl
    have hr : D * (muDen * sumNat n (fun j => M k j * (x j).natAbs)) * w k =
        muDen * D * (sumNat n (fun j => M k j * (x j).natAbs) * w k) := by ac_rfl
    rw [← hl, ← hr]
    exact hmul2
  have hstep2 : sumNat n (fun j => M k j * (x j).natAbs) * w k ≤
      (x k).natAbs * sumNat n (fun j => M k j * w j) := by
    rw [← sumNat_mul_right, ← sumNat_mul_left]
    apply sumNat_le_sumNat
    intro j hj
    have hmul := Nat.mul_le_mul_left (M k j) (hmax j hj)
    have ha : M k j * (x j).natAbs * w k = M k j * ((x j).natAbs * w k) := by ac_rfl
    have hb : M k j * ((x k).natAbs * w j) = (x k).natAbs * (M k j * w j) := by ac_rfl
    rw [ha, ← hb]
    exact hmul
  have hstep3 : muDen * D * (sumNat n (fun j => M k j * (x j).natAbs) * w k) ≤
      muDen * (x k).natAbs * (D * sumNat n (fun j => M k j * w j)) := by
    have h1 := Nat.mul_le_mul_left (muDen * D) hstep2
    have hr : muDen * D * ((x k).natAbs * sumNat n (fun j => M k j * w j)) =
        muDen * (x k).natAbs * (D * sumNat n (fun j => M k j * w j)) := by ac_rfl
    rw [← hr]
    exact h1
  have hstep4 : muDen * (x k).natAbs * (D * sumNat n (fun j => M k j * w j)) <
      C * muDen * ((x k).natAbs * w k) := by
    have hpos : 0 < muDen * (x k).natAbs := Nat.mul_pos hmuDen hxk_pos
    have hlt := Nat.mul_lt_mul_of_pos_left (hcert k hk) hpos
    have hr : muDen * (x k).natAbs * (C * w k) = C * muDen * ((x k).natAbs * w k) := by ac_rfl
    rw [← hr]
    exact hlt
  have hfin : D * muNum * ((x k).natAbs * w k) < C * muDen * ((x k).natAbs * w k) :=
    Nat.lt_of_le_of_lt (Nat.le_trans hstep1 hstep3) hstep4
  exact Nat.lt_of_mul_lt_mul_right hfin

/-! ## 3. Instantiation on Ouyang's Exceptional Order-18 Extremizer A_18 = K_2 box G_9 -/

def popcount3 (x : Nat) : Nat :=
  (x &&& 1) + ((x >>> 1) &&& 1) + ((x >>> 2) &&& 1)

def g9Adj (x y : Nat) : Nat :=
  if x < 8 && y < 8 then
    if popcount3 (x ^^^ y) == 1 then 1 else 0
  else if (x == 8 && y == 0) || (x == 0 && y == 8) then 1
  else 0

def a18Adj (u v : Nat) : Nat :=
  let bu := u / 9
  let bv := v / 9
  let xu := u % 9
  let xv := v % 9
  if bu == bv then g9Adj xu xv
  else if xu == xv then 1
  else 0

def a18RadialClass (u : Nat) : Nat :=
  let x := u % 9
  if x == 8 then 0 else popcount3 x + 1

def a18Weight (u : Nat) : Nat :=
  match a18RadialClass u with
  | 0 => 328
  | 1 => 1000
  | 2 => 906
  | 3 => 879
  | _ => 866

/-- Explicit kernel-decided finite certificate check on Fin 18 (explicitly noted as `decide`). -/
theorem a18_weight_pos_fin : ∀ u : Fin 18, 0 < a18Weight u.1 := by decide

/-- Explicit kernel-decided strict Collatz-Wielandt cut 81/20 on Fin 18. -/
theorem a18_cw_cut_fin : ∀ u : Fin 18,
    20 * sumNat 18 (fun v => a18Adj u.1 v * a18Weight v) < 81 * a18Weight u.1 := by decide

/-- Universal spectral corollary for A_18: EVERY nonnegative rational eigenvalue
    mu = muNum / muDen of A_18 satisfies mu < 81/20 and mu^2 < 17 = 18 - 1.
    (The spectral implication is proved algebraically via `collatzWielandt_strict_of_nonneg_eigenpair`.) -/
theorem a18_every_nonneg_rational_eigenvalue_sq_lt_17
    (x : Nat → Int) (muNum muDen : Nat) (hmuDen : 0 < muDen)
    (heigen : ∀ i, i < 18 →
      (muDen : Int) * sumInt 18 (fun j => (a18Adj i j : Int) * x j) = (muNum : Int) * x i)
    (hnz : ∃ i, i < 18 ∧ x i ≠ 0) :
    20 * muNum < 81 * muDen ∧ muNum * muNum < 17 * muDen * muDen := by
  have hlt : 20 * muNum < 81 * muDen :=
    collatzWielandt_strict_of_nonneg_eigenpair 18 (by omega) a18Adj a18Weight x 81 20
      muNum muDen (by omega) hmuDen
      (fun i hi => a18_weight_pos_fin ⟨i, hi⟩)
      (fun i hi => a18_cw_cut_fin ⟨i, hi⟩)
      heigen hnz
  refine ⟨hlt, ?_⟩
  have hsq1 : (20 * muNum) * (20 * muNum) < (81 * muDen) * (81 * muDen) :=
    Nat.mul_lt_mul_of_lt_of_lt hlt hlt
  have h6561 : 81 * 81 < 17 * 20 * 20 := by omega
  have hsq2 : (81 * muDen) * (81 * muDen) < 17 * (20 * muDen) * (20 * muDen) := by
    have h1 : (81 * muDen) * (81 * muDen) = (81 * 81) * (muDen * muDen) := by ac_rfl
    have h2 : 17 * (20 * muDen) * (20 * muDen) = (17 * 20 * 20) * (muDen * muDen) := by ac_rfl
    have hden2 : 0 < muDen * muDen := Nat.mul_pos hmuDen hmuDen
    rw [h1, h2]
    exact Nat.mul_lt_mul_of_pos_right h6561 hden2
  have hcomb : (20 * 20) * (muNum * muNum) < (20 * 20) * (17 * muDen * muDen) := by
    have hl : (20 * muNum) * (20 * muNum) = (20 * 20) * (muNum * muNum) := by ac_rfl
    have hr : 17 * (20 * muDen) * (20 * muDen) = (20 * 20) * (17 * muDen * muDen) := by ac_rfl
    rw [← hl, ← hr]
    exact Nat.lt_trans hsq1 hsq2
  exact Nat.lt_of_mul_lt_mul_left hcomb

/-! ## 4. Universal Hypercube Parity Bipartiteness (All Dimensions d : Nat) -/

def flipBit {d : Nat} (b : Fin d) (v : Fin d → Bool) : Fin d → Bool :=
  fun i => if i = b then !v i else v i

def cubeParity : (d : Nat) → (Fin d → Bool) → Bool
  | 0, _ => false
  | d + 1, v => xor (v ⟨d, Nat.lt_succ_self d⟩) (cubeParity d (fun i => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩))

theorem xor_not_left (a b : Bool) : xor (!a) b = !(xor a b) := by
  cases a <;> cases b <;> rfl

theorem xor_not_right (a b : Bool) : xor a (!b) = !(xor a b) := by
  cases a <;> cases b <;> rfl

/-- Every single-bit flip in Q_d strictly inverts the hypercube XOR parity (all d : Nat). -/
theorem cubeParity_flipBit (d : Nat) (b : Fin d) (v : Fin d → Bool) :
    cubeParity d (flipBit b v) = !(cubeParity d v) := by
  induction d with
  | zero => exact Fin.elim0 b
  | succ m ih =>
      simp only [cubeParity, flipBit]
      by_cases htop : b.1 = m
      · have hbeq : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = b := Fin.ext htop.symm
        simp only [hbeq, ite_true]
        have hlow : (fun i : Fin m =>
            if (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (m + 1)) = b
            then !(v ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
            else v ⟨i.1, Nat.lt_succ_of_lt i.2⟩) =
            (fun i : Fin m => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩) := by
          funext i
          have hi : i.1 < m := i.2
          have hne : (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (m + 1)) ≠ b := by
            intro heq
            have hval : i.1 = b.1 := congrArg (fun x : Fin (m + 1) => x.1) heq
            omega
          simp only [hne, ite_false]
        rw [hlow, xor_not_left]
      · have hb_lt : b.1 < m := by
          have hbm : b.1 < m + 1 := b.2
          omega
        have hne_top : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ b := by
          intro heq
          have hval : m = b.1 := congrArg (fun x : Fin (m + 1) => x.1) heq
          omega
        simp only [hne_top, ite_false]
        let b' : Fin m := ⟨b.1, hb_lt⟩
        have hlow : (fun i : Fin m =>
            if (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (m + 1)) = b
            then !(v ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
            else v ⟨i.1, Nat.lt_succ_of_lt i.2⟩) =
            flipBit b' (fun i : Fin m => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩) := by
          funext i
          simp only [flipBit]
          by_cases hib : i = b'
          · have h1 : (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (m + 1)) = b := by
              apply Fin.ext
              exact congrArg (fun x : Fin m => x.1) hib
            simp only [h1, ite_true]
            simp only [hib, ite_true]
          · have h1 : (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (m + 1)) ≠ b := by
              intro heq
              apply hib
              apply Fin.ext
              exact congrArg (fun x : Fin (m + 1) => x.1) heq
            simp only [h1, ite_false]
            simp only [hib, ite_false]
        rw [hlow, ih b' (fun i => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩), xor_not_right]

theorem hypercube_bipartite_no_same_parity_edge (d : Nat) (b : Fin d) (v : Fin d → Bool) :
    cubeParity d (flipBit b v) ≠ cubeParity d v := by
  rw [cubeParity_flipBit]
  cases cubeParity d v <;> decide

/-! ## 5. Exact MergedPaperAssembly Equality-Classification Bridge -/

structure SpectralOrder (R : Type) where
  le : R → R → Prop
  lt : R → R → Prop
  le_of_eq : ∀ a b, a = b → le a b
  le_of_lt : ∀ a b, lt a b → le a b
  lt_of_le_of_lt : ∀ a b c, le a b → lt b c → lt a c
  ne_of_lt : ∀ a b, lt a b → a ≠ b

structure MergedPaperModel (R : Type) (ord : SpectralOrder R) where
  Fam : Nat → Type
  rho : {n : Nat} → Fam n → R
  target : Nat → R
  isStar : {n : Nat} → Fam n → Prop
  a18Bound : R
  secondExtremalR : Nat → R
  star_eq_target : ∀ {n : Nat} (K : Fam n), isStar K → rho K = target n
  order18_nonstar : ∀ (K : Fam 18), ¬ isStar K → ord.le (rho K) a18Bound
  a18_lt_target : ord.lt a18Bound (target 18)
  order19_nonstar : ∀ (n : Nat), 19 ≤ n → ∀ (K : Fam n), ¬ isStar K → ord.le (rho K) (secondExtremalR n)
  secondExtremal_lt_target : ∀ (n : Nat), 19 ≤ n → ord.lt (secondExtremalR n) (target n)
  obstruction17 : ∃ (K : Fam 17), ord.lt (target 17) (rho K)

/-- Pure-Init formalization of Ouyang's `MergedPaperAssembly.exactSharpStarThreshold_of_order18_and_secondExtremal`:
    proves BOTH the upper bound `rho K <= target n` AND the exact biconditional
    equality classification `rho K = target n <-> isStar K` for all n >= 18,
    together with optimality at n = 17. -/
theorem exactSharpStarThreshold_with_equality_classification
    {R : Type} {ord : SpectralOrder R} (M : MergedPaperModel R ord) :
    (∀ (n : Nat), 18 ≤ n → ∀ (K : M.Fam n),
      ord.le (M.rho K) (M.target n) ∧ (M.rho K = M.target n ↔ M.isStar K)) ∧
    (∃ (K : M.Fam 17), ord.lt (M.target 17) (M.rho K)) := by
  refine ⟨?_, M.obstruction17⟩
  intro n hn K
  have hstrict : ¬ M.isStar K → ord.lt (M.rho K) (M.target n) := by
    intro hns
    by_cases hn18 : n = 18
    · subst hn18
      exact ord.lt_of_le_of_lt _ _ _ (M.order18_nonstar K hns) M.a18_lt_target
    · have hn19 : 19 ≤ n := by omega
      exact ord.lt_of_le_of_lt _ _ _ (M.order19_nonstar n hn19 K hns)
        (M.secondExtremal_lt_target n hn19)
  constructor
  · by_cases hs : M.isStar K
    · exact ord.le_of_eq _ _ (M.star_eq_target K hs)
    · exact ord.le_of_lt _ _ (hstrict hs)
  · constructor
    · intro heq
      by_cases hs : M.isStar K
      · exact hs
      · exact False.elim (ord.ne_of_lt _ _ (hstrict hs) heq)
    · intro hs
      exact M.star_eq_target K hs

#print axioms collatzWielandt_strict_of_nonneg_eigenpair
#print axioms a18_every_nonneg_rational_eigenvalue_sq_lt_17
#print axioms hypercube_bipartite_no_same_parity_edge
#print axioms exactSharpStarThreshold_with_equality_classification

end HypercubeStarCWNoperron
