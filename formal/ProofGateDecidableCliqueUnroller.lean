-- SPDX-FileCopyrightText: 2026 AlpLab Research
-- SPDX-License-Identifier: MIT
-- ProofGate DecidableCliqueUnroller v2.0.0: Pure-Init Lean 4.36.0 soundness, completeness & extremal witnesses
-- Zero axiom gaps, zero Classical.decRel, zero Nat.land, zero Mathlib overhead.

set_option autoImplicit false
set_option warningAsError true

namespace ProofGate.DecidableCliqueUnroller

-- Computable finite simple graph representation without Classical.decRel.
structure DecAdjGraph (n : Nat) where
  adj : Fin n -> Fin n -> Bool
  symm : forall u v : Fin n, adj u v = adj v u
  loopless : forall u : Fin n, adj u u = false

-- Strictly ordered Fin^3 triangle-free specification.
def TriangleFreeProp {n : Nat} (G : DecAdjGraph n) : Prop :=
  forall a b c : Fin n,
    a.val < b.val -> b.val < c.val ->
      Not (G.adj a b = true /\ G.adj b c = true /\ G.adj a c = true)

-- Strictly ordered Fin^4 K4-free specification.
def K4FreeProp {n : Nat} (G : DecAdjGraph n) : Prop :=
  forall a b c d : Fin n,
    a.val < b.val -> b.val < c.val -> c.val < d.val ->
      Not (G.adj a b = true /\ G.adj a c = true /\ G.adj a d = true /\
           G.adj b c = true /\ G.adj b d = true /\ G.adj c d = true)

-- Strictly ordered Fin^5 K5-free specification.
def K5FreeProp {n : Nat} (G : DecAdjGraph n) : Prop :=
  forall a b c d e : Fin n,
    a.val < b.val -> b.val < c.val -> c.val < d.val -> d.val < e.val ->
      Not (G.adj a b = true /\ G.adj a c = true /\ G.adj a d = true /\ G.adj a e = true /\
           G.adj b c = true /\ G.adj b d = true /\ G.adj b e = true /\
           G.adj c d = true /\ G.adj c e = true /\ G.adj d e = true)

-- Universal predicate over all triangles in G (for non-clique-free witnesses such as Erdos-Laskar G_23).
def AllTrianglesHoldProp {n : Nat} (G : DecAdjGraph n)
    (pred : Fin n -> Fin n -> Fin n -> Bool) : Prop :=
  forall a b c : Fin n,
    a.val < b.val -> b.val < c.val ->
    G.adj a b = true -> G.adj b c = true -> G.adj a c = true ->
      pred a b c = true

-- Top-level bounded universal Bool quantifier over Fin n.
def allFinGo (n : Nat) (p : Fin n -> Bool) : (i : Nat) -> i <= n -> Bool
  | 0, _ => true
  | k + 1, hi =>
    if p ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hi⟩ then
      allFinGo n p k (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hi))
    else
      false

def allFin (n : Nat) (p : Fin n -> Bool) : Bool :=
  allFinGo n p n (Nat.le_refl n)

-- Top-level bounded Nat summation over Fin n (for computable degree & clique counting).
def sumFinGo (n : Nat) (f : Fin n -> Nat) : (i : Nat) -> i <= n -> Nat
  | 0, _ => 0
  | k + 1, hi =>
    f ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hi⟩ +
      sumFinGo n f k (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hi))

def sumFin (n : Nat) (f : Fin n -> Nat) : Nat :=
  sumFinGo n f n (Nat.le_refl n)

def degOf {n : Nat} (G : DecAdjGraph n) (u : Fin n) : Nat :=
  sumFin n (fun v => if G.adj u v then 1 else 0)

theorem allFinGo_sound {n : Nat} (p : Fin n -> Bool) :
    forall (i : Nat) (hi : i <= n),
      allFinGo n p i hi = true ->
      forall (j : Fin n), j.val < i -> p j = true := by
  intro i
  induction i with
  | zero =>
    intro _ _ j hj
    exact False.elim (Nat.not_lt_zero j.val hj)
  | succ k ih =>
    intro hi hgo j hj
    unfold allFinGo at hgo
    cases hp : p ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hi⟩ with
    | false =>
      rw [hp] at hgo
      simp at hgo
    | true =>
      rw [hp] at hgo
      simp at hgo
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
      | inl hlt =>
        exact ih (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hi)) hgo j hlt
      | inr heq =>
        have hfin : j = ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hi⟩ := Fin.ext heq
        rw [hfin]
        exact hp

theorem allFinGo_complete {n : Nat} (p : Fin n -> Bool) :
    forall (i : Nat) (hi : i <= n),
      (forall (j : Fin n), j.val < i -> p j = true) ->
      allFinGo n p i hi = true := by
  intro i
  induction i with
  | zero =>
    intro _ _
    rfl
  | succ k ih =>
    intro hi hall
    unfold allFinGo
    have hk : k < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hi
    have hpk : p ⟨k, hk⟩ = true := hall ⟨k, hk⟩ (Nat.lt_succ_self k)
    rw [hpk]
    simp
    exact ih (Nat.le_of_lt hk) (fun j hj => hall j (Nat.lt_trans hj (Nat.lt_succ_self k)))

theorem allFin_sound {n : Nat} (p : Fin n -> Bool)
    (h : allFin n p = true) (j : Fin n) : p j = true :=
  allFinGo_sound p n (Nat.le_refl n) h j j.isLt

theorem allFin_complete {n : Nat} (p : Fin n -> Bool)
    (h : forall j : Fin n, p j = true) : allFin n p = true :=
  allFinGo_complete p n (Nat.le_refl n) (fun j _ => h j)

-- Early-pruned Fin^3 triangle-free unroller.
def triangleFreeUnrolled {n : Nat} (G : DecAdjGraph n) : Bool :=
  allFin n (fun a =>
    allFin n (fun b =>
      if a.val < b.val && G.adj a b then
        allFin n (fun c =>
          if b.val < c.val then
            !(G.adj b c && G.adj a c)
          else
            true)
      else
        true))

-- Early-pruned Fin^4 K4-free unroller.
def k4FreeUnrolled {n : Nat} (G : DecAdjGraph n) : Bool :=
  allFin n (fun a =>
    allFin n (fun b =>
      if a.val < b.val && G.adj a b then
        allFin n (fun c =>
          if b.val < c.val && G.adj a c && G.adj b c then
            allFin n (fun d =>
              if c.val < d.val then
                !(G.adj a d && G.adj b d && G.adj c d)
              else
                true)
          else
            true)
      else
        true))

-- Early-pruned Fin^5 K5-free unroller.
def k5FreeUnrolled {n : Nat} (G : DecAdjGraph n) : Bool :=
  allFin n (fun a =>
    allFin n (fun b =>
      if a.val < b.val && G.adj a b then
        allFin n (fun c =>
          if b.val < c.val && G.adj a c && G.adj b c then
            allFin n (fun d =>
              if c.val < d.val && G.adj a d && G.adj b d && G.adj c d then
                allFin n (fun e =>
                  if d.val < e.val then
                    !(G.adj a e && G.adj b e && G.adj c e && G.adj d e)
                  else
                    true)
              else
                true)
          else
            true)
      else
        true))

-- Early-pruned universal triangle-predicate unroller.
def allTrianglesHoldUnrolled {n : Nat} (G : DecAdjGraph n)
    (pred : Fin n -> Fin n -> Fin n -> Bool) : Bool :=
  allFin n (fun a =>
    allFin n (fun b =>
      if a.val < b.val && G.adj a b then
        allFin n (fun c =>
          if b.val < c.val && G.adj b c && G.adj a c then
            pred a b c
          else
            true)
      else
        true))

-- Early-pruned exact triangle counter over strictly ordered Fin^3.
def countTrianglesUnrolled {n : Nat} (G : DecAdjGraph n) : Nat :=
  sumFin n (fun a =>
    sumFin n (fun b =>
      if a.val < b.val && G.adj a b then
        sumFin n (fun c =>
          if b.val < c.val && G.adj b c && G.adj a c then 1 else 0)
      else
        0))

-- Soundness & Completeness (K3).
theorem triangleFree_of_unrolled {n : Nat} (G : DecAdjGraph n)
    (h : triangleFreeUnrolled G = true) : TriangleFreeProp G := by
  intro a b c hab hbc htri
  rcases htri with ⟨habE, hbcE, hacE⟩
  have ha := allFin_sound _ h a
  have hb := allFin_sound _ ha b
  have hcond_ab : (decide (a.val < b.val) && G.adj a b) = true := by
    simp [hab, habE]
  simp only [hcond_ab, ite_true] at hb
  have hc := allFin_sound _ hb c
  simp [hbc, hbcE, hacE] at hc

theorem unrolled_of_triangleFree {n : Nat} (G : DecAdjGraph n)
    (h : TriangleFreeProp G) : triangleFreeUnrolled G = true := by
  unfold triangleFreeUnrolled
  apply allFin_complete
  intro a
  apply allFin_complete
  intro b
  by_cases hab : a.val < b.val
  · cases habE : G.adj a b with
    | false => simp [hab]
    | true =>
      simp [hab]
      apply allFin_complete
      intro c
      by_cases hbc : b.val < c.val
      · simp [hbc]
        cases hbcE : G.adj b c with
        | false => simp
        | true =>
          cases hacE : G.adj a c with
          | false => simp
          | true =>
            exfalso
            exact h a b c hab hbc ⟨habE, hbcE, hacE⟩
      · simp [hbc]
  · simp [hab]

theorem triangleFreeUnrolled_iff {n : Nat} (G : DecAdjGraph n) :
    triangleFreeUnrolled G = true <-> TriangleFreeProp G :=
  ⟨triangleFree_of_unrolled G, unrolled_of_triangleFree G⟩

-- Soundness & Completeness (K4).
theorem k4Free_of_unrolled {n : Nat} (G : DecAdjGraph n)
    (h : k4FreeUnrolled G = true) : K4FreeProp G := by
  intro a b c d hab hbc hcd hk4
  rcases hk4 with ⟨habE, hacE, hadE, hbcE, hbdE, hcdE⟩
  have ha := allFin_sound _ h a
  have hb := allFin_sound _ ha b
  have hcond_ab : (decide (a.val < b.val) && G.adj a b) = true := by
    simp [hab, habE]
  simp only [hcond_ab, ite_true] at hb
  have hc := allFin_sound _ hb c
  have hcond_c : (decide (b.val < c.val) && G.adj a c && G.adj b c) = true := by
    simp [hbc, hacE, hbcE]
  simp only [hcond_c, ite_true] at hc
  have hd := allFin_sound _ hc d
  simp [hcd, hadE, hbdE, hcdE] at hd

theorem unrolled_of_k4Free {n : Nat} (G : DecAdjGraph n)
    (h : K4FreeProp G) : k4FreeUnrolled G = true := by
  unfold k4FreeUnrolled
  apply allFin_complete
  intro a
  apply allFin_complete
  intro b
  by_cases hab : a.val < b.val
  · cases habE : G.adj a b with
    | false => simp [hab]
    | true =>
      simp [hab]
      apply allFin_complete
      intro c
      by_cases hbc : b.val < c.val
      · cases hacE : G.adj a c with
        | false => simp [hbc]
        | true =>
          cases hbcE : G.adj b c with
          | false => simp [hbc]
          | true =>
            simp [hbc]
            apply allFin_complete
            intro d
            by_cases hcd : c.val < d.val
            · simp [hcd]
              cases hadE : G.adj a d with
              | false => simp
              | true =>
                cases hbdE : G.adj b d with
                | false => simp
                | true =>
                  cases hcdE : G.adj c d with
                  | false => simp
                  | true =>
                    exfalso
                    exact h a b c d hab hbc hcd ⟨habE, hacE, hadE, hbcE, hbdE, hcdE⟩
            · simp [hcd]
      · simp [hbc]
  · simp [hab]

theorem k4FreeUnrolled_iff {n : Nat} (G : DecAdjGraph n) :
    k4FreeUnrolled G = true <-> K4FreeProp G :=
  ⟨k4Free_of_unrolled G, unrolled_of_k4Free G⟩

-- Soundness & Completeness (K5).
theorem k5Free_of_unrolled {n : Nat} (G : DecAdjGraph n)
    (h : k5FreeUnrolled G = true) : K5FreeProp G := by
  intro a b c d e hab hbc hcd hde hk5
  rcases hk5 with ⟨habE, hacE, hadE, haeE, hbcE, hbdE, hbeE, hcdE, hceE, hdeE⟩
  have ha := allFin_sound _ h a
  have hb := allFin_sound _ ha b
  have hcond_ab : (decide (a.val < b.val) && G.adj a b) = true := by
    simp [hab, habE]
  simp only [hcond_ab, ite_true] at hb
  have hc := allFin_sound _ hb c
  have hcond_c : (decide (b.val < c.val) && G.adj a c && G.adj b c) = true := by
    simp [hbc, hacE, hbcE]
  simp only [hcond_c, ite_true] at hc
  have hd := allFin_sound _ hc d
  have hcond_d : (decide (c.val < d.val) && G.adj a d && G.adj b d && G.adj c d) = true := by
    simp [hcd, hadE, hbdE, hcdE]
  simp only [hcond_d, ite_true] at hd
  have he := allFin_sound _ hd e
  simp [hde, haeE, hbeE, hceE, hdeE] at he

theorem unrolled_of_k5Free {n : Nat} (G : DecAdjGraph n)
    (h : K5FreeProp G) : k5FreeUnrolled G = true := by
  unfold k5FreeUnrolled
  apply allFin_complete
  intro a
  apply allFin_complete
  intro b
  by_cases hab : a.val < b.val
  · cases habE : G.adj a b with
    | false => simp [hab]
    | true =>
      simp [hab]
      apply allFin_complete
      intro c
      by_cases hbc : b.val < c.val
      · cases hacE : G.adj a c with
        | false => simp [hbc]
        | true =>
          cases hbcE : G.adj b c with
          | false => simp [hbc]
          | true =>
            simp [hbc]
            apply allFin_complete
            intro d
            by_cases hcd : c.val < d.val
            · cases hadE : G.adj a d with
              | false => simp [hcd]
              | true =>
                cases hbdE : G.adj b d with
                | false => simp [hcd]
                | true =>
                  cases hcdE : G.adj c d with
                  | false => simp [hcd]
                  | true =>
                    simp [hcd]
                    apply allFin_complete
                    intro e
                    by_cases hde : d.val < e.val
                    · simp [hde]
                      cases haeE : G.adj a e with
                      | false => simp
                      | true =>
                        cases hbeE : G.adj b e with
                        | false => simp
                        | true =>
                          cases hceE : G.adj c e with
                          | false => simp
                          | true =>
                            cases hdeE : G.adj d e with
                            | false => simp
                            | true =>
                              exfalso
                              exact h a b c d e hab hbc hcd hde
                                ⟨habE, hacE, hadE, haeE, hbcE, hbdE, hbeE, hcdE, hceE, hdeE⟩
                    · simp [hde]
            · simp [hcd]
      · simp [hbc]
  · simp [hab]

theorem k5FreeUnrolled_iff {n : Nat} (G : DecAdjGraph n) :
    k5FreeUnrolled G = true <-> K5FreeProp G :=
  ⟨k5Free_of_unrolled G, unrolled_of_k5Free G⟩

-- Soundness & Completeness (Universal Triangle Predicate).
theorem allTrianglesHold_of_unrolled {n : Nat} (G : DecAdjGraph n)
    (pred : Fin n -> Fin n -> Fin n -> Bool)
    (h : allTrianglesHoldUnrolled G pred = true) :
    AllTrianglesHoldProp G pred := by
  intro a b c hab hbc habE hbcE hacE
  have ha := allFin_sound _ h a
  have hb := allFin_sound _ ha b
  have hcond_ab : (decide (a.val < b.val) && G.adj a b) = true := by
    simp [hab, habE]
  simp only [hcond_ab, ite_true] at hb
  have hc := allFin_sound _ hb c
  have hcond_c : (decide (b.val < c.val) && G.adj b c && G.adj a c) = true := by
    simp [hbc, hbcE, hacE]
  simp only [hcond_c, ite_true] at hc
  exact hc

theorem unrolled_of_allTrianglesHold {n : Nat} (G : DecAdjGraph n)
    (pred : Fin n -> Fin n -> Fin n -> Bool)
    (h : AllTrianglesHoldProp G pred) :
    allTrianglesHoldUnrolled G pred = true := by
  unfold allTrianglesHoldUnrolled
  apply allFin_complete
  intro a
  apply allFin_complete
  intro b
  by_cases hab : a.val < b.val
  · cases habE : G.adj a b with
    | false => simp [hab]
    | true =>
      simp [hab]
      apply allFin_complete
      intro c
      by_cases hbc : b.val < c.val
      · cases hbcE : G.adj b c with
        | false => simp [hbc]
        | true =>
          cases hacE : G.adj a c with
          | false => simp [hbc]
          | true =>
            simp [hbc]
            exact h a b c hab hbc habE hbcE hacE
      · simp [hbc]
  · simp [hab]

theorem allTrianglesHoldUnrolled_iff {n : Nat} (G : DecAdjGraph n)
    (pred : Fin n -> Fin n -> Fin n -> Bool) :
    allTrianglesHoldUnrolled G pred = true <-> AllTrianglesHoldProp G pred :=
  ⟨allTrianglesHold_of_unrolled G pred, unrolled_of_allTrianglesHold G pred⟩

-- Nat.testBit adjacency helper (zero Nat.land overhead under --trust=0).
def maskAdj (masks : Array Nat) {n : Nat} (u v : Fin n) : Bool :=
  Nat.testBit (masks.getD u.val 0) v.val

-- Tactic macros: close clique-free (k=3,4,5) and universal-triangle goals via kernel decide.
macro "unroll_clique_free" : tactic =>
  `(tactic|
    first
    | (apply triangleFree_of_unrolled; decide)
    | (apply k4Free_of_unrolled; decide)
    | (apply k5Free_of_unrolled; decide))

macro "unroll_all_triangles" : tactic =>
  `(tactic| (apply allTrianglesHold_of_unrolled; decide))

-- Witness 1: Pentagon C_5 (n = 5), R(3,3) triangle-free witness.
def c5Adj (u v : Fin 5) : Bool :=
  let d := (u.val + 5 - v.val) % 5
  d == 1 || d == 4

def c5Graph : DecAdjGraph 5 where
  adj := c5Adj
  symm := by decide
  loopless := by decide

theorem c5_triangle_free : TriangleFreeProp c5Graph := by
  unroll_clique_free

-- Witness 2: Circulant R(3,4) witness on n = 8 (differences {1,4,7} mod 8).
def r34Adj (u v : Fin 8) : Bool :=
  let d := (u.val + 8 - v.val) % 8
  d == 1 || d == 4 || d == 7

def r34Graph : DecAdjGraph 8 where
  adj := r34Adj
  symm := by decide
  loopless := by decide

theorem r34_triangle_free : TriangleFreeProp r34Graph := by
  unroll_clique_free

-- Witness 3: Petersen graph (n = 10), triangle-free via Nat.testBit.
def petersenMasks : Array Nat :=
  #[50, 69, 138, 276, 521, 385, 770, 548, 104, 208]

def petersenAdj (u v : Fin 10) : Bool :=
  maskAdj petersenMasks u v

def petersenGraph : DecAdjGraph 10 where
  adj := petersenAdj
  symm := by decide
  loopless := by decide

theorem petersen_triangle_free : TriangleFreeProp petersenGraph := by
  unroll_clique_free

-- Witness 4: Clebsch / Folded 5-cube graph (n = 16), triangle-free without Nat.land.
def popcount4 (x : Nat) : Nat :=
  (x % 2) + ((x / 2) % 2) + ((x / 4) % 2) + ((x / 8) % 2)

def xor4 (a b : Nat) : Nat :=
  (if (a % 2) != (b % 2) then 1 else 0) +
  (if ((a / 2) % 2) != ((b / 2) % 2) then 2 else 0) +
  (if ((a / 4) % 2) != ((b / 4) % 2) then 4 else 0) +
  (if ((a / 8) % 2) != ((b / 8) % 2) then 8 else 0)

def clebschAdj (u v : Fin 16) : Bool :=
  let w := popcount4 (xor4 u.val v.val)
  w == 1 || w == 4

def clebschGraph : DecAdjGraph 16 where
  adj := clebschAdj
  symm := by decide
  loopless := by decide

theorem clebsch_triangle_free : TriangleFreeProp clebschGraph := by
  unroll_clique_free

-- Witness 5: Paley P_17 (n = 17), R(4,4) = 18 K4-free witness.
def isQuadRes17 (d : Nat) : Bool :=
  d == 1 || d == 2 || d == 4 || d == 8 || d == 9 || d == 13 || d == 15 || d == 16

def paley17Adj (u v : Fin 17) : Bool :=
  if u.val == v.val then false
  else
    let d := (u.val + 17 - v.val) % 17
    isQuadRes17 d

def paley17Graph : DecAdjGraph 17 where
  adj := paley17Adj
  symm := by decide
  loopless := by decide

theorem paley17_k4_free : K4FreeProp paley17Graph := by
  unroll_clique_free

-- Witness 6: Greenwood-Gleason Cayley graph on Z_13 (n = 13) certifying R(5,3) = 14.
-- Cubic residues {1, 5, 8, 12} mod 13 are triangle-free; non-residues {2,3,4,6,7,9,10,11} are K5-free.
def isCubicRes13 (d : Nat) : Bool :=
  d == 1 || d == 5 || d == 8 || d == 12

def cayley13CubicAdj (u v : Fin 13) : Bool :=
  if u.val == v.val then false
  else isCubicRes13 ((u.val + 13 - v.val) % 13)

def cayley13CubicGraph : DecAdjGraph 13 where
  adj := cayley13CubicAdj
  symm := by decide
  loopless := by decide

def cayley13R53Adj (u v : Fin 13) : Bool :=
  if u.val == v.val then false
  else !(isCubicRes13 ((u.val + 13 - v.val) % 13))

def cayley13R53Graph : DecAdjGraph 13 where
  adj := cayley13R53Adj
  symm := by decide
  loopless := by decide

theorem cayley13Cubic_triangle_free : TriangleFreeProp cayley13CubicGraph := by
  unroll_clique_free

theorem cayley13R53_k5_free : K5FreeProp cayley13R53Graph := by
  unroll_clique_free

-- Witness 7: Erdos-Laskar G_23 (n = 23, 133 edges, 63 triangles) disproving 3n/2 triangle degree-sum.
def erdosLaskar23Adj (u v : Fin 23) : Bool :=
  if u.val == v.val then false
  else
    (u.val < 14 && 14 <= v.val) ||
    (v.val < 14 && 14 <= u.val) ||
    (u.val < 14 && v.val < 14 && u.val / 2 == v.val / 2)

def erdosLaskar23Graph : DecAdjGraph 23 where
  adj := erdosLaskar23Adj
  symm := by decide
  loopless := by decide

def erdosLaskar23DegBoundPred (a b c : Fin 23) : Bool :=
  decide (2 * (degOf erdosLaskar23Graph a + degOf erdosLaskar23Graph b + degOf erdosLaskar23Graph c) < 3 * 23)

theorem erdosLaskar23_triangle_count_eq_63 :
    countTrianglesUnrolled erdosLaskar23Graph = 63 := by
  decide

theorem erdosLaskar23_all_triangles_deg_lt_three_halves :
    AllTrianglesHoldProp erdosLaskar23Graph erdosLaskar23DegBoundPred := by
  unroll_all_triangles

#print axioms allFinGo_sound
#print axioms allFinGo_complete
#print axioms allFin_sound
#print axioms allFin_complete
#print axioms triangleFree_of_unrolled
#print axioms unrolled_of_triangleFree
#print axioms triangleFreeUnrolled_iff
#print axioms k4Free_of_unrolled
#print axioms unrolled_of_k4Free
#print axioms k4FreeUnrolled_iff
#print axioms k5Free_of_unrolled
#print axioms unrolled_of_k5Free
#print axioms k5FreeUnrolled_iff
#print axioms allTrianglesHold_of_unrolled
#print axioms unrolled_of_allTrianglesHold
#print axioms allTrianglesHoldUnrolled_iff
#print axioms c5_triangle_free
#print axioms r34_triangle_free
#print axioms petersen_triangle_free
#print axioms clebsch_triangle_free
#print axioms paley17_k4_free
#print axioms cayley13Cubic_triangle_free
#print axioms cayley13R53_k5_free
#print axioms erdosLaskar23_triangle_count_eq_63
#print axioms erdosLaskar23_all_triangles_deg_lt_three_halves

end ProofGate.DecidableCliqueUnroller
