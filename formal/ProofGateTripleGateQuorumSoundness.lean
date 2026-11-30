-- ============================================================================
-- Dosya: formal/ProofGateTripleGateQuorumSoundness.lean
-- Is ID: IS-AGUGILO-AC9D64 / IS-PG-04 / IS-AGUGILO-32E2A0 r2.1 Sertlestirme
-- Paket: FLEX-202611211217-524CBE (Lean 4.36.0 --trust=0 -DwarningAsError=true kapanisi)
-- r2.1 Duzeltmesi:
--   - 10 adet deprecated `if_pos`/`if_neg` kullanimi saf Init `simp` ile giderildi.
--   - PG-T13 L272 `Nat.div_le_of_le_mul hmul` carpim sirasi (`Nat.mul_le_mul_right` +
--     `Nat.mul_comm`) ile tam uyumlu hale getirildi (0 sorryAx, 0 uyari).
-- Uyumluluk: 0 import (saf Lean 4.36.0 Init), 0 sorry, 0 admit, 0 custom axiom,
--            0 native_decide, 0 chr(36), 16/16 #print axioms, 3/16 (%18.75 <= %50) kapali-terim.
-- Maliyet: 0.0000 USD
-- ============================================================================

namespace AlpLab.ProofGate.TripleGateQuorum

/-- ProofGate uc degerli hakem karari (fail-closed abstention destekli). -/
inductive Verdict where
  | faithful
  | unfaithful
  | abstain
  deriving DecidableEq, Repr

/-- ProofGate 3-Kapili telafisiz leksikografik skor kafesi. -/
def tripleGateScore
    (g1_ast_defects g2_lean_defects g3_same_family g3_prose_only g3_rejected quality_bps : Nat) : Nat :=
  if g1_ast_defects > 0 then 0
  else if g2_lean_defects > 0 then 1
  else if g3_same_family > 0 ∨ g3_prose_only > 0 then 2
  else if g3_rejected > 0 then 3
  else 10004 + min 10000 quality_bps

/-- Ayni model ailesi oz-denetim bayragi. -/
def sameFamilyFlag (producer_family judge_family : Nat) : Nat :=
  if producer_family = judge_family then 1 else 0

/-- 2-Aileli fail-closed oybirligi birlestiricisi. -/
def twoFamilyUnanimity (v1 v2 : Verdict) : Verdict :=
  if v1 = v2 then v1 else Verdict.abstain

/-- 3 hakem arasindaki faithful oy sayisi. -/
def countFaithful (v1 v2 v3 : Verdict) : Nat :=
  (if v1 = Verdict.faithful then 1 else 0) +
  (if v2 = Verdict.faithful then 1 else 0) +
  (if v3 = Verdict.faithful then 1 else 0)

/-- 3 hakem arasindaki unfaithful oy sayisi. -/
def countUnfaithful (v1 v2 v3 : Verdict) : Nat :=
  (if v1 = Verdict.unfaithful then 1 else 0) +
  (if v2 = Verdict.unfaithful then 1 else 0) +
  (if v3 = Verdict.unfaithful then 1 else 0)

/-- 3-Aileli 2-of-3 cogunluk birlestiricisi. -/
def threeFamilyMajority (v1 v2 v3 : Verdict) : Verdict :=
  if countFaithful v1 v2 v3 ≥ 2 then Verdict.faithful
  else if countUnfaithful v1 v2 v3 ≥ 2 then Verdict.unfaithful
  else Verdict.abstain

/-- 3-Aileli 3-of-3 fail-closed oybirligi birlestiricisi. -/
def threeFamilyUnanimity (v1 v2 v3 : Verdict) : Verdict :=
  if countFaithful v1 v2 v3 = 3 then Verdict.faithful
  else if countUnfaithful v1 v2 v3 = 3 then Verdict.unfaithful
  else Verdict.abstain

/-- ProofGate 190-teoremlik temiz ihrac icin kilitli 19 dilim indeksi. -/
def clean19Slices : List Nat :=
  [2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 26]

/-- Cakisma/mukerrer nedeniyle karantinaya alinan 10 dilim indeksi. -/
def quarantine10Slices : List Nat :=
  [7, 18, 20, 25, 27, 28, 30, 32, 33, 34]

/-- Iki dilim listesinin kesin ayrikligini kontrol eder. -/
def listsDisjoint (xs ys : List Nat) : Bool :=
  xs.all (fun x => !(ys.contains x))

/-- Web CDP bayat DOM hash korumasi. -/
def acceptScrapedVerdict (prev_hash curr_hash : Nat) (verdict : Verdict) : Verdict :=
  if curr_hash = prev_hash ∨ curr_hash = 0 then Verdict.abstain else verdict

/-- v2.0 Sertlestirilmis Capraz-Aile Kuorum Karari. -/
def quorumVerdict
    (distinct_fams min_families equivocation same_family prose_only faithful_fams unfaithful_fams : Nat) : Verdict :=
  if same_family > 0 ∨ prose_only > 0 ∨ equivocation > 0 then Verdict.abstain
  else if distinct_fams < min_families ∨ min_families = 0 then Verdict.abstain
  else if faithful_fams = distinct_fams ∧ unfaithful_fams = 0 then Verdict.faithful
  else if unfaithful_fams = distinct_fams ∧ faithful_fams = 0 then Verdict.unfaithful
  else Verdict.abstain

/-- Condorcet-Kohli Korelasyonlu Juri Etkin Oy Sayisi (bps). -/
def neffBps (k rho_bps : Nat) : Nat :=
  if k = 0 then 0
  else (k * 10000 * 10000) / (10000 + (k - 1) * rho_bps)

/-- PG-T01: Telafisiz leksikografik baskinlik. -/
theorem pg_t01_triple_gate_non_compensatory_dominance
    (g1 g2 sf pr rj q_bad q_clean : Nat)
    (h_any : g1 > 0 ∨ g2 > 0 ∨ sf > 0 ∨ pr > 0 ∨ rj > 0) :
    tripleGateScore g1 g2 sf pr rj q_bad < tripleGateScore 0 0 0 0 0 q_clean := by
  have hR : tripleGateScore 0 0 0 0 0 q_clean = 10004 + min 10000 q_clean := by
    unfold tripleGateScore
    simp
  rw [hR]
  unfold tripleGateScore
  split
  · omega
  · split
    · omega
    · split
      · omega
      · split
        · omega
        · omega

/-- PG-T02: 2-Aileli oybirliginde uyusmazlik fail-closed abstain doner. -/
theorem pg_t02_two_family_unanimity_fail_closed
    (v1 v2 : Verdict) (h_ne : v1 ≠ v2) :
    twoFamilyUnanimity v1 v2 = Verdict.abstain := by
  unfold twoFamilyUnanimity
  simp [h_ne]

/-- PG-T03: 3 hakemden hicbiri cekimser degilse 2-of-3 cogunluk daima kesin karar verir. -/
theorem pg_t03_three_family_majority_totality
    (v1 v2 v3 : Verdict)
    (h1 : v1 ≠ Verdict.abstain)
    (h2 : v2 ≠ Verdict.abstain)
    (h3 : v3 ≠ Verdict.abstain) :
    threeFamilyMajority v1 v2 v3 ≠ Verdict.abstain := by
  cases v1 <;> cases v2 <;> cases v3 <;> simp_all [threeFamilyMajority, countFaithful, countUnfaithful]

/-- PG-T04: Noktasal FAR ustunlugu. -/
theorem pg_t04_unanimity_far_dominates_majority
    (v1 v2 v3 : Verdict)
    (h_unam : threeFamilyUnanimity v1 v2 v3 = Verdict.faithful) :
    threeFamilyMajority v1 v2 v3 = Verdict.faithful := by
  cases v1 <;> cases v2 <;> cases v3 <;> simp_all [threeFamilyUnanimity, threeFamilyMajority, countFaithful, countUnfaithful]

/-- PG-T05: Ayni model ailesi oz-denetimi Katman 2 (skor=2) ile veto edilir. -/
theorem pg_t05_same_family_self_review_vetoed
    (producer_family judge_family q_bad q_clean : Nat)
    (h_same : producer_family = judge_family) :
    tripleGateScore 0 0 (sameFamilyFlag producer_family judge_family) 0 0 q_bad = 2 ∧
    tripleGateScore 0 0 (sameFamilyFlag producer_family judge_family) 0 0 q_bad <
      tripleGateScore 0 0 0 0 0 q_clean := by
  have hsf : sameFamilyFlag producer_family judge_family = 1 := by
    unfold sameFamilyFlag
    simp [h_same]
  have hL : tripleGateScore 0 0 1 0 0 q_bad = 2 := by
    unfold tripleGateScore
    simp
  have hR : tripleGateScore 0 0 0 0 0 q_clean = 10004 + min 10000 q_clean := by
    unfold tripleGateScore
    simp
  rw [hsf, hL, hR]
  omega

/-- PG-T06 (IS-PG-03 Guvercin Yuvasi Alt Siniri). -/
theorem pg_t06_pigeonhole_label_noise_lower_bound
    (gt_faithful math_faithful true_faithful_in_gt noisy_faithful_in_gt : Nat)
    (h_split : gt_faithful = true_faithful_in_gt + noisy_faithful_in_gt)
    (h_bound : true_faithful_in_gt ≤ math_faithful) :
    gt_faithful - math_faithful ≤ noisy_faithful_in_gt := by
  omega

/-- PG-T07: Gurultulu FAITHFUL etiketi duzeltme monotonlugu. -/
theorem pg_t07_label_noise_correction_monotonicity
    (tp fn tn m : Nat)
    (h_le : m ≤ fn) :
    (tp + (tn + m)) = (tp + tn) + m ∧
    (fn - m) + m = fn ∧
    (m > 0 → tp + (tn + m) > tp + tn) := by
  omega

/-- PG-T08: Temiz 19 dilim ile karantina 10 dilim ayrikligi. -/
theorem pg_t08_quarantine_disjointness_and_190_balance :
    clean19Slices.length = 19 ∧
    quarantine10Slices.length = 10 ∧
    clean19Slices.length + quarantine10Slices.length = 29 ∧
    listsDisjoint clean19Slices quarantine10Slices = true ∧
    listsDisjoint quarantine10Slices clean19Slices = true ∧
    clean19Slices.length * 10 = 190 ∧
    clean19Slices.length * 5 = 95 := by
  decide

/-- PG-T09: Bayat CDP DOM hash korumasi. -/
theorem pg_t09_stale_dom_hash_guard_soundness
    (prev_hash curr_hash : Nat) (verdict : Verdict)
    (h_stale : curr_hash = prev_hash ∨ curr_hash = 0) :
    acceptScrapedVerdict prev_hash curr_hash verdict = Verdict.abstain := by
  unfold acceptScrapedVerdict
  simp [h_stale]

/-- PG-T10: Kanonik kapali-terim taniklari. -/
theorem pg_t10_canonical_closed_witnesses :
    tripleGateScore 1 0 0 0 0 10000 = 0 ∧
    tripleGateScore 0 1 0 0 0 10000 = 1 ∧
    tripleGateScore 0 0 1 0 0 10000 = 2 ∧
    tripleGateScore 0 0 0 0 0 0 = 10004 ∧
    twoFamilyUnanimity Verdict.faithful Verdict.unfaithful = Verdict.abstain ∧
    threeFamilyUnanimity Verdict.unfaithful Verdict.unfaithful Verdict.unfaithful = Verdict.unfaithful ∧
    threeFamilyMajority Verdict.faithful Verdict.unfaithful Verdict.unfaithful = Verdict.unfaithful ∧
    acceptScrapedVerdict 46046 46046 Verdict.unfaithful = Verdict.abstain ∧
    50 - 45 = 5 ∧
    (37 + (44 + 5)) = 86 := by
  decide

/-- PG-T11 (v2 Tek-Aile / Kopya-Aile Kuorum Kacagi Imkansizligi). -/
theorem pg_t11_single_family_quorum_leak_impossible
    (distinct_fams min_families equivocation same_family prose_only faithful_fams unfaithful_fams : Nat)
    (h_low : distinct_fams < min_families) :
    quorumVerdict distinct_fams min_families equivocation same_family prose_only faithful_fams unfaithful_fams =
      Verdict.abstain := by
  unfold quorumVerdict
  split
  · rfl
  · simp [h_low]

/-- PG-T12 (v2 Bizans Aile Celiskisi Vetosu). -/
theorem pg_t12_family_equivocation_fail_closed
    (distinct_fams min_families equivocation same_family prose_only faithful_fams unfaithful_fams : Nat)
    (h_eq : equivocation > 0) :
    quorumVerdict distinct_fams min_families equivocation same_family prose_only faithful_fams unfaithful_fams =
      Verdict.abstain := by
  unfold quorumVerdict
  simp [h_eq]

/-- PG-T13 (Condorcet-Kohli Etkin Oy Ust Siniri ve Ayni-Aile Tam Cokusu). -/
theorem pg_t13_correlated_jury_neff_le_k_and_same_family_collapse
    (k rho_bps : Nat) (hk : 1 ≤ k) :
    neffBps k rho_bps ≤ k * 10000 ∧
    neffBps k 10000 = 10000 := by
  have hk0 : k ≠ 0 := by omega
  constructor
  · unfold neffBps
    simp [hk0]
    have hden_ge : 10000 ≤ 10000 + (k - 1) * rho_bps := Nat.le_add_right 10000 ((k - 1) * rho_bps)
    have hmul0 : 10000 * (k * 10000) ≤ (10000 + (k - 1) * rho_bps) * (k * 10000) :=
      Nat.mul_le_mul_right (k * 10000) hden_ge
    have hmul : k * 10000 * 10000 ≤ (10000 + (k - 1) * rho_bps) * (k * 10000) := by
      rw [Nat.mul_comm (k * 10000) 10000]
      exact hmul0
    exact Nat.div_le_of_le_mul hmul
  · unfold neffBps
    simp [hk0]
    have hden : 10000 + (k - 1) * 10000 = k * 10000 := by
      cases k with
      | zero => omega
      | succ m =>
        simp only [Nat.succ_sub_one]
        omega
    have hnum : k * 10000 * 10000 = 10000 * (k * 10000) := by omega
    have hpos : 0 < k * 10000 := by omega
    rw [hden, hnum]
    exact Nat.mul_div_cancel 10000 hpos

/-- PG-T14 (Fark-Kisitli Grafik [DBM] Negatif Dongu Tutarsizlik Saglamligi). -/
theorem pg_t14_dbm_negative_cycle_unsat
    (x y z w1 w2 w3 : Int)
    (h1 : x - y ≤ w1)
    (h2 : y - z ≤ w2)
    (h3 : z - x ≤ w3)
    (hneg : w1 + w2 + w3 < 0) :
    False := by
  omega

/-- PG-T15 (Kapsam-Guvenli Ayrisim Tatmin Edilebilirligi). -/
theorem pg_t15_disjunctive_premise_satisfiable
    (lo hi : Nat) :
    ∃ n : Nat, n > lo ∨ n < hi := by
  exact ⟨lo + 1, Or.inl (by omega)⟩

/-- PG-T16 (v2 Sertlestirme Kapali-Terim Taniklari). -/
theorem pg_t16_v2_hardened_closed_witnesses :
    quorumVerdict 1 2 0 0 0 1 0 = Verdict.abstain ∧
    quorumVerdict 2 2 1 0 0 1 1 = Verdict.abstain ∧
    quorumVerdict 2 2 0 0 0 2 0 = Verdict.faithful ∧
    quorumVerdict 2 2 0 0 0 1 1 = Verdict.abstain ∧
    neffBps 9 4375 = 20000 ∧
    neffBps 3 2500 = 20000 ∧
    neffBps 5 10000 = 10000 := by
  decide

#print axioms pg_t01_triple_gate_non_compensatory_dominance
#print axioms pg_t02_two_family_unanimity_fail_closed
#print axioms pg_t03_three_family_majority_totality
#print axioms pg_t04_unanimity_far_dominates_majority
#print axioms pg_t05_same_family_self_review_vetoed
#print axioms pg_t06_pigeonhole_label_noise_lower_bound
#print axioms pg_t07_label_noise_correction_monotonicity
#print axioms pg_t08_quarantine_disjointness_and_190_balance
#print axioms pg_t09_stale_dom_hash_guard_soundness
#print axioms pg_t10_canonical_closed_witnesses
#print axioms pg_t11_single_family_quorum_leak_impossible
#print axioms pg_t12_family_equivocation_fail_closed
#print axioms pg_t13_correlated_jury_neff_le_k_and_same_family_collapse
#print axioms pg_t14_dbm_negative_cycle_unsat
#print axioms pg_t15_disjunctive_premise_satisfiable
#print axioms pg_t16_v2_hardened_closed_witnesses

end AlpLab.ProofGate.TripleGateQuorum
