-- SPDX-License-Identifier: MIT
-- SwitchConn-Gate k=1 Matroid Intersection Rank Inequality & Alpess Corridor Backup Soundness
-- Paket: FLEX-202611290432-E9C3AA (based on KOTA-K4-keremp309-202611290335 / IS-AKEREMP-F825B7)
-- Konu: KONU-4-ONCU-ARGE-VITRIN | Repo: github/proofgate
-- Source: Kern, Firbas, Sorge (2026), arXiv:2611.32927v1 (LATIN 2026); BLG-BF595DAC (Alpess continuous pricing)
-- Zero imports, zero incomplete proofs, zero custom axioms, Lean 4.36.0 compatible.

set_option autoImplicit false
set_option warningAsError true

namespace SwitchConnGate

def boolToNat : Bool -> Nat
  | true => 1
  | false => 0

/-- Cardinality of a Boolean subset mask over `Fin m`. -/
def countMask : (m : Nat) -> (Fin m -> Bool) -> Nat
  | 0, _ => 0
  | m + 1, S =>
      boolToNat (S ⟨m, Nat.lt_succ_self m⟩) +
      countMask m (fun i => S ⟨i.1, Nat.lt_succ_of_lt i.2⟩)

def maskInter {m : Nat} (A B : Fin m -> Bool) : Fin m -> Bool :=
  fun i => A i && B i

def maskComp {m : Nat} (A : Fin m -> Bool) : Fin m -> Bool :=
  fun i => !(A i)

def maskSub {m : Nat} (A B : Fin m -> Bool) : Prop :=
  ∀ i : Fin m, A i = true -> B i = true

theorem maskInter_sub_left {m : Nat} (A B : Fin m -> Bool) :
    maskSub (maskInter A B) A := by
  intro i h
  simp only [maskInter, Bool.and_eq_true] at h
  exact h.1

theorem maskInter_sub_right {m : Nat} (A B : Fin m -> Bool) :
    maskSub (maskInter A B) B := by
  intro i h
  simp only [maskInter, Bool.and_eq_true] at h
  exact h.2

theorem boolToNat_partition (b a : Bool) :
    boolToNat b = boolToNat (b && a) + boolToNat (b && !a) := by
  cases b <;> cases a <;> rfl

theorem countMask_partition (m : Nat) (I A : Fin m -> Bool) :
    countMask m I = countMask m (maskInter I A) + countMask m (maskInter I (maskComp A)) := by
  induction m with
  | zero => rfl
  | succ k ih =>
      unfold countMask
      have hsub := ih (fun i => I ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (fun i => A ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
      have hstep := boolToNat_partition (I ⟨k, Nat.lt_succ_self k⟩) (A ⟨k, Nat.lt_succ_self k⟩)
      change boolToNat (I ⟨k, Nat.lt_succ_self k⟩) + countMask k (fun i => I ⟨i.1, Nat.lt_succ_of_lt i.2⟩) =
        (boolToNat (I ⟨k, Nat.lt_succ_self k⟩ && A ⟨k, Nat.lt_succ_self k⟩) +
          countMask k (maskInter (fun i => I ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (fun i => A ⟨i.1, Nat.lt_succ_of_lt i.2⟩))) +
        (boolToNat (I ⟨k, Nat.lt_succ_self k⟩ && !(A ⟨k, Nat.lt_succ_self k⟩)) +
          countMask k (maskInter (fun i => I ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (maskComp (fun i => A ⟨i.1, Nat.lt_succ_of_lt i.2⟩))))
      omega

/-- Finite matroid on ground set `Fin m` with independence predicate and rank function. -/
structure FinMatroid (m : Nat) where
  indep : (Fin m -> Bool) -> Prop
  rank : (Fin m -> Bool) -> Nat
  hereditary : ∀ I J, maskSub J I -> indep I -> indep J
  rank_mono : ∀ A B, maskSub A B -> rank A ≤ rank B
  rank_eq_card_of_indep : ∀ I, indep I -> rank I = countMask m I

/-- Theorem 1 (Edmonds Matroid Intersection Weak Duality / SwitchConn-Gate Rank Inequality):
    For any common independent set I of M1 (graphic matroid) and M2 (port-partition matroid)
    and any bipartition A of E, |I| <= r1(A) + r2(E - A). -/
theorem matroid_intersection_rank_inequality {m : Nat}
    (M1 M2 : FinMatroid m) (I A : Fin m -> Bool)
    (hI : M1.indep I ∧ M2.indep I) :
    countMask m I ≤ M1.rank A + M2.rank (maskComp A) := by
  have hpart := countMask_partition m I A
  have hI1 : M1.indep (maskInter I A) :=
    M1.hereditary I (maskInter I A) (maskInter_sub_left I A) hI.1
  have hI2 : M2.indep (maskInter I (maskComp A)) :=
    M2.hereditary I (maskInter I (maskComp A)) (maskInter_sub_left I (maskComp A)) hI.2
  have h1 : countMask m (maskInter I A) ≤ M1.rank A := by
    rw [← M1.rank_eq_card_of_indep (maskInter I A) hI1]
    exact M1.rank_mono (maskInter I A) A (maskInter_sub_right I A)
  have h2 : countMask m (maskInter I (maskComp A)) ≤ M2.rank (maskComp A) := by
    rw [← M2.rank_eq_card_of_indep (maskInter I (maskComp A)) hI2]
    exact M2.rank_mono (maskInter I (maskComp A)) (maskComp A) (maskInter_sub_right I (maskComp A))
  omega

/-- Theorem 2 (Strong Duality Optimality Certificate):
    If |I| = r1(A) + r2(E - A) for some bipartition A, then I is maximum cardinality
    among all common independent sets. -/
theorem matroid_intersection_optimality_cert {m : Nat}
    (M1 M2 : FinMatroid m) (I A : Fin m -> Bool)
    (hCert : countMask m I = M1.rank A + M2.rank (maskComp A)) :
    ∀ J, (M1.indep J ∧ M2.indep J) -> countMask m J ≤ countMask m I := by
  intro J hJ
  have hle := matroid_intersection_rank_inequality M1 M2 J A hJ
  omega

/-- Theorem 3 (Global Connectivity Spanning-Tree Obstruction):
    If there exists a bipartition A with r1(A) + r2(E - A) < n - 1,
    then no switch-connected spanning tree of size n - 1 exists. -/
theorem switchconn_spanning_tree_obstruction {m n : Nat}
    (M1 M2 : FinMatroid m) (A : Fin m -> Bool)
    (hObs : M1.rank A + M2.rank (maskComp A) < n - 1) :
    ∀ I, (M1.indep I ∧ M2.indep I) -> countMask m I < n - 1 := by
  intro I hI
  have hle := matroid_intersection_rank_inequality M1 M2 I A hI
  omega

/-- Theorem 4 (Port-Switch Bottleneck Bound):
    If r1(empty) = 0, then |I| <= r2(E) (number of active switches). -/
theorem switchconn_port_bottleneck_bound {m : Nat}
    (M1 M2 : FinMatroid m) (I : Fin m -> Bool)
    (hI : M1.indep I ∧ M2.indep I)
    (hEmpty1 : M1.rank (fun _ => false) = 0) :
    countMask m I ≤ M2.rank (fun _ => true) := by
  have hle := matroid_intersection_rank_inequality M1 M2 I (fun _ => false) hI
  have hcomp : maskComp (m := m) (fun _ => false) = (fun _ => true) := by
    funext i; rfl
  rw [hEmpty1, hcomp] at hle
  omega

/-- Theorem 5 (Graphic Connectivity Bottleneck Bound):
    If r2(empty) = 0, then |I| <= r1(E) = |V| - c(V, E). -/
theorem switchconn_graph_bottleneck_bound {m : Nat}
    (M1 M2 : FinMatroid m) (I : Fin m -> Bool)
    (hI : M1.indep I ∧ M2.indep I)
    (hEmpty2 : M2.rank (fun _ => false) = 0) :
    countMask m I ≤ M1.rank (fun _ => true) := by
  have hle := matroid_intersection_rank_inequality M1 M2 I (fun _ => true) hI
  have hcomp : maskComp (m := m) (fun _ => true) = (fun _ => false) := by
    funext i; rfl
  rw [hcomp, hEmpty2] at hle
  omega

-- ============================================================================
-- Concrete K_4 SwitchConn-Gate Witness (n = 4, m = 6, 3 switches of size 2)
-- Edges: e0=(0,1)[P0], e1=(0,3)[P0], e2=(1,2)[P1], e3=(1,3)[P1], e4=(2,0)[P2], e5=(2,3)[P2]
-- ============================================================================

def k4Edge : Fin 6 -> Nat × Nat
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (0, 3)
  | ⟨2, _⟩ => (1, 2)
  | ⟨3, _⟩ => (1, 3)
  | ⟨4, _⟩ => (2, 0)
  | ⟨5, _⟩ => (2, 3)

def k4Switch : Fin 6 -> Nat
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 2

def bitAt (mask : Nat) (idx : Nat) : Bool :=
  (mask >>> idx) &&& 1 == 1

def k4MaskCount (mask : Nat) : Nat :=
  (List.range 6).foldl (fun acc i => acc + if bitAt mask i then 1 else 0) 0

def k4IsFullRainbow (mask : Nat) : Bool :=
  let s0 := (if bitAt mask 0 then 1 else 0) + (if bitAt mask 1 then 1 else 0)
  let s1 := (if bitAt mask 2 then 1 else 0) + (if bitAt mask 3 then 1 else 0)
  let s2 := (if bitAt mask 4 then 1 else 0) + (if bitAt mask 5 then 1 else 0)
  s0 == 1 && s1 == 1 && s2 == 1

def k4Adj (mask : Nat) (u v : Nat) : Bool :=
  (List.range 6).any fun i =>
    if h : i < 6 then
      let (a, b) := k4Edge ⟨i, h⟩
      bitAt mask i && ((a == u && b == v) || (a == v && b == u))
    else false

def k4StepReach (mask : Nat) (reach : List Bool) : List Bool :=
  (List.range 4).map fun v =>
    reach.getD v false ||
    (List.range 4).any fun u => reach.getD u false && k4Adj mask u v

def k4IsConnected (mask : Nat) : Bool :=
  let r0 := [true, false, false, false]
  let r1 := k4StepReach mask r0
  let r2 := k4StepReach mask r1
  let r3 := k4StepReach mask r2
  r3.all id

def k4IsRainbowSpanningTree (mask : Nat) : Bool :=
  k4IsFullRainbow mask && k4MaskCount mask == 3 && k4IsConnected mask

/-- Theorem 6: Exactly 8 full 1-per-switch configurations exist on K_4 (2^3 = 8). -/
theorem k4_full_rainbow_configs_eq_8 :
    ((List.range 64).filter k4IsFullRainbow).length = 8 := by decide

/-- Theorem 7: Exactly 7 of the 8 configurations are rainbow spanning trees
    (the 1 excluded config is the rainbow triangle {e0=(0,1), e2=(1,2), e4=(2,0)}). -/
theorem k4_rainbow_spanning_trees_eq_7 :
    ((List.range 64).filter k4IsRainbowSpanningTree).length = 7 := by decide

/-- Theorem 8: Primary tree {e0=(0,1), e2=(1,2), e5=(2,3)} (mask = 1+4+32 = 37) is valid. -/
theorem k4_primary_tree_valid : k4IsRainbowSpanningTree 37 = true := by decide

/-- Theorem 9: When primary edge e0=(0,1) fails, backup tree {e1=(0,3), e2=(1,2), e4=(2,0)}
    (mask = 2+4+16 = 22) avoids e0 and remains a valid rainbow spanning tree. -/
theorem k4_failover_backup_tree_valid :
    bitAt 22 0 = false ∧ k4IsRainbowSpanningTree 22 = true := by decide

/-- Theorem 10: The rainbow triangle {e0=(0,1), e2=(1,2), e4=(2,0)} (mask = 1+4+16 = 21)
    is full rainbow but NOT connected to vertex 3, hence rejected by SwitchConn-Gate. -/
theorem k4_rainbow_triangle_rejected :
    k4IsFullRainbow 21 = true ∧ k4IsConnected 21 = false ∧ k4IsRainbowSpanningTree 21 = false := by decide

-- ============================================================================
-- Alpess Continuous Tariff & Corridor Backup Failover Soundness (BLG-BF595DAC)
-- P_baz(d) = B + r * max(0, d - D) in exact integer cents
-- ============================================================================

def hingeCostCents (B D r d : Nat) : Nat :=
  B + r * (d - D)

/-- Theorem 11: Continuous hinge tariff is always at least base tariff B. -/
theorem hingeCostCents_ge_base (B D r d : Nat) :
    B ≤ hingeCostCents B D r d := by
  unfold hingeCostCents
  omega

/-- Theorem 12: Continuous hinge tariff is monotone non-decreasing in distance d. -/
theorem hingeCostCents_mono (B D r d1 d2 : Nat) (h : d1 ≤ d2) :
    hingeCostCents B D r d1 ≤ hingeCostCents B D r d2 := by
  unfold hingeCostCents
  have hsub : d1 - D ≤ d2 - D := Nat.sub_le_sub_right h D
  have hmul : r * (d1 - D) ≤ r * (d2 - D) := Nat.mul_le_mul_left r hsub
  omega

/-- Theorem 13 (Global r-Lipschitz Continuity for Corridor Backup Failover):
    If backup corridor leg distance d2 >= primary d1, tariff surcharge is bounded by r * (d2 - d1). -/
theorem hingeCostCents_lipschitz (B D r d1 d2 : Nat) (h : d1 ≤ d2) :
    hingeCostCents B D r d2 - hingeCostCents B D r d1 ≤ r * (d2 - d1) := by
  unfold hingeCostCents
  have hdiff : (d2 - D) - (d1 - D) ≤ d2 - d1 := by omega
  have hmul : r * ((d2 - D) - (d1 - D)) ≤ r * (d2 - d1) := Nat.mul_le_mul_left r hdiff
  have hdist : r * (d2 - D) - r * (d1 - D) = r * ((d2 - D) - (d1 - D)) :=
    (Nat.mul_sub_left_distrib r (d2 - D) (d1 - D)).symm
  omega

/-- Theorem 14 (3-Edge Spanning Tree Failover Aggregate Surcharge Bound):
    Total failover tariff delta across 3 corridor legs is bounded by r * sum(delta_d_i). -/
theorem corridor_3leg_failover_surcharge_bound
    (B D r p1 p2 p3 b1 b2 b3 : Nat)
    (h1 : p1 ≤ b1) (h2 : p2 ≤ b2) (h3 : p3 ≤ b3) :
    (hingeCostCents B D r b1 - hingeCostCents B D r p1) +
    (hingeCostCents B D r b2 - hingeCostCents B D r p2) +
    (hingeCostCents B D r b3 - hingeCostCents B D r p3) ≤
    r * (b1 - p1) + r * (b2 - p2) + r * (b3 - p3) := by
  have l1 := hingeCostCents_lipschitz B D r p1 b1 h1
  have l2 := hingeCostCents_lipschitz B D r p2 b2 h2
  have l3 := hingeCostCents_lipschitz B D r p3 b3 h3
  omega

/-- Theorem 15 (Veron k>=3 15% Consolidation Discount Soundness):
    Applying ROUND_HALF_UP(c * 8500 / 10000) never exceeds base tariff c for any c >= 0. -/
def veronDiscountCents (c : Nat) : Nat :=
  (c * 8500 + 5000) / 10000

theorem veronDiscountCents_le_base (c : Nat) :
    veronDiscountCents c ≤ c := by
  unfold veronDiscountCents
  omega

#print axioms maskInter_sub_left
#print axioms maskInter_sub_right
#print axioms boolToNat_partition
#print axioms countMask_partition
#print axioms matroid_intersection_rank_inequality
#print axioms matroid_intersection_optimality_cert
#print axioms switchconn_spanning_tree_obstruction
#print axioms switchconn_port_bottleneck_bound
#print axioms switchconn_graph_bottleneck_bound
#print axioms k4_full_rainbow_configs_eq_8
#print axioms k4_rainbow_spanning_trees_eq_7
#print axioms k4_primary_tree_valid
#print axioms k4_failover_backup_tree_valid
#print axioms k4_rainbow_triangle_rejected
#print axioms hingeCostCents_ge_base
#print axioms hingeCostCents_mono
#print axioms hingeCostCents_lipschitz
#print axioms corridor_3leg_failover_surcharge_bound
#print axioms veronDiscountCents_le_base

end SwitchConnGate
