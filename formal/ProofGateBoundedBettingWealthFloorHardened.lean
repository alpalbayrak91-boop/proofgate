-- SPDX-License-Identifier: MIT
-- ============================================================================
-- Dosya: formal/ProofGateBoundedBettingWealthFloorHardened.lean
-- Gorev: KOMUTAN-HAKEM-BLG-917B724A (KONU-3-LEAN4-META-DENETIM / ProofGate)
-- Hakem: taylanyaylan78@gmail.com (KURAL-9: uretici=kota_doldurucu != hakem)
-- Amac:  BLG-917B724A bagimsiz denetiminde tespit edilen D1 (negatif girdi
--        ters isaretli sermaye kacagi) ve D2/D3 (cok adimli betTrajectory
--        kapasite/taban/tip korumasizligi) aciklarini kapatan T15..T18
--        Lean 4.36.0 bicimsel ispati.
-- Uyumluluk: 0 imports (saf Lean 4.36.0 Init), 0 sorry, 0 admit, 0 axiom,
--            0 native_decide, 0 chr(36), 0 warning, 4/4 #print axioms.
-- Maliyet: 0.0000 USD
-- ============================================================================

namespace AlpLab.ProofGate.BoundedBettingWealthFloorHardened

/-- Domain-guarded floor-rounded gain (zero on any non-positive input; eliminates div-mode drift). -/
def rawGainIntSafe (surplus lam r : Int) : Int :=
  if surplus ≤ 0 ∨ lam ≤ 0 ∨ r ≤ 0 then
    0
  else
    (surplus * lam * r) / 100000000

/-- Domain-guarded ceiling-rounded loss (zero on any non-positive input; eliminates div-mode drift). -/
def rawLossIntSafe (surplus lam lossMag : Int) : Int :=
  if surplus ≤ 0 ∨ lam ≤ 0 ∨ lossMag ≤ 0 then
    0
  else
    (surplus * lam * lossMag + 99999999) / 100000000

/-- Hardened signed-Int floor-protected bounded betting step. -/
def betStepIntSafe (w floor lam r : Int) : Int :=
  let s := w - floor
  if r ≥ 0 then
    w + rawGainIntSafe s lam r
  else
    w - rawLossIntSafe s lam (-r)

/-- Fail-closed multi-step trajectory loop with per-step stake & return cap enforcement. -/
def boundedBettingTrajectoryLoop (w floor lamMax rMax : Int) : List (Int × Int) → Int
  | [] => w
  | (lam, r) :: rest =>
    if lam < 0 ∨ lam > lamMax then
      -28000
    else if r < -10000 ∨ r > rMax then
      -27000
    else
      boundedBettingTrajectoryLoop (betStepIntSafe w floor lam r) floor lamMax rMax rest

/-- Fail-closed multi-step ProofGate decision kernel (`boundedBettingTrajectoryGateBps`). -/
def boundedBettingTrajectoryGateBps
    (w floor lamMax rMax : Int) (steps : List (Int × Int)) : Int :=
  if floor < 0 ∨ w < floor ∨ lamMax < 0 ∨ lamMax > 10000 ∨ rMax < 0 then
    -30000
  else
    boundedBettingTrajectoryLoop w floor lamMax rMax steps

private theorem safe_loss_le_surplus
    (s lam lossMag : Int)
    (hs : 0 ≤ s) (hlam1 : lam ≤ 10000)
    (hlm0 : 0 ≤ lossMag) (hlm1 : lossMag ≤ 10000) :
    rawLossIntSafe s lam lossMag ≤ s := by
  unfold rawLossIntSafe
  split
  · exact hs
  · have h1 : s * lam ≤ s * 10000 := Int.mul_le_mul_of_nonneg_left hlam1 hs
    have h2 : (s * lam) * lossMag ≤ (s * 10000) * lossMag :=
      Int.mul_le_mul_of_nonneg_right h1 hlm0
    have h3 : (s * 10000) * lossMag ≤ (s * 10000) * 10000 :=
      Int.mul_le_mul_of_nonneg_left hlm1 (by omega)
    have h4 : s * lam * lossMag ≤ s * 100000000 := by
      have hTrans := Int.le_trans h2 h3
      omega
    omega

/-- T15: Unconditional non-negativity and non-positive domain clamping of `rawGainIntSafe` / `rawLossIntSafe`. -/
theorem bb_t15_safe_gain_loss_nonneg_and_domain_guarded
    (s lam r lossMag : Int) :
    0 ≤ rawGainIntSafe s lam r ∧
    0 ≤ rawLossIntSafe s lam lossMag ∧
    (s ≤ 0 ∨ lam ≤ 0 ∨ r ≤ 0 → rawGainIntSafe s lam r = 0) ∧
    (s ≤ 0 ∨ lam ≤ 0 ∨ lossMag ≤ 0 → rawLossIntSafe s lam lossMag = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold rawGainIntSafe
    split
    · omega
    · rename_i hNot
      have hs : 0 < s := by omega
      have hl : 0 < lam := by omega
      have hr : 0 < r := by omega
      have h1 : 0 ≤ s * lam := Int.mul_nonneg (by omega) (by omega)
      have h2 : 0 ≤ s * lam * r := Int.mul_nonneg h1 (by omega)
      omega
  · unfold rawLossIntSafe
    split
    · omega
    · rename_i hNot
      have hs : 0 < s := by omega
      have hl : 0 < lam := by omega
      have hlm : 0 < lossMag := by omega
      have h1 : 0 ≤ s * lam := Int.mul_nonneg (by omega) (by omega)
      have h2 : 0 ≤ s * lam * lossMag := Int.mul_nonneg h1 (by omega)
      omega
  · intro hBad
    unfold rawGainIntSafe
    split
    · rfl
    · rename_i hNot
      exact False.elim (hNot hBad)
  · intro hBad
    unfold rawLossIntSafe
    split
    · rfl
    · rename_i hNot
      exact False.elim (hNot hBad)

private theorem safe_step_preserves_floor
    (w floor lam r : Int)
    (hw : floor ≤ w) (hlam1 : lam ≤ 10000) (hr : -10000 ≤ r) :
    floor ≤ betStepIntSafe w floor lam r := by
  unfold betStepIntSafe
  dsimp only
  split
  · have hG := (bb_t15_safe_gain_loss_nonneg_and_domain_guarded (w - floor) lam r 0).1
    omega
  · have hL := safe_loss_le_surplus (w - floor) lam (-r) (by omega) hlam1 (by omega) (by omega)
    omega

private theorem traj_loop_valid
    (w floor lamMax rMax : Int) (steps : List (Int × Int))
    (hf : 0 ≤ floor) (hw : floor ≤ w) (hlm1 : lamMax ≤ 10000)
    (hValid : ∀ pair ∈ steps, 0 ≤ pair.1 ∧ pair.1 ≤ lamMax ∧ -10000 ≤ pair.2 ∧ pair.2 ≤ rMax) :
    floor ≤ boundedBettingTrajectoryLoop w floor lamMax rMax steps ∧
    0 ≤ boundedBettingTrajectoryLoop w floor lamMax rMax steps := by
  induction steps generalizing w with
  | nil =>
    unfold boundedBettingTrajectoryLoop
    exact ⟨hw, by omega⟩
  | cons hd tl ih =>
    rcases hd with ⟨lam, r⟩
    unfold boundedBettingTrajectoryLoop
    have hHd := hValid (lam, r) (List.Mem.head tl)
    split
    · omega
    · split
      · omega
      · have hNext : floor ≤ betStepIntSafe w floor lam r :=
          safe_step_preserves_floor w floor lam r hw (by omega) hHd.2.2.1
        have hTl : ∀ pair ∈ tl, 0 ≤ pair.1 ∧ pair.1 ≤ lamMax ∧ -10000 ≤ pair.2 ∧ pair.2 ≤ rMax :=
          fun pair hp => hValid pair (List.Mem.tail (lam, r) hp)
        exact ih (betStepIntSafe w floor lam r) hNext hTl

/-- T16: Valid multi-step trajectory gate strictly preserves capital floor and non-negativity. -/
theorem bb_t16_trajectory_gate_valid_preserves_floor_and_nonneg
    (w floor lamMax rMax : Int) (steps : List (Int × Int))
    (hf : 0 ≤ floor) (hw : floor ≤ w)
    (hlm0 : 0 ≤ lamMax) (hlm1 : lamMax ≤ 10000) (hrm : 0 ≤ rMax)
    (hValid : ∀ pair ∈ steps, 0 ≤ pair.1 ∧ pair.1 ≤ lamMax ∧ -10000 ≤ pair.2 ∧ pair.2 ≤ rMax) :
    floor ≤ boundedBettingTrajectoryGateBps w floor lamMax rMax steps ∧
    0 ≤ boundedBettingTrajectoryGateBps w floor lamMax rMax steps := by
  unfold boundedBettingTrajectoryGateBps
  split
  · omega
  · exact traj_loop_valid w floor lamMax rMax steps hf hw hlm1 hValid

private theorem traj_loop_veto_on_bad_step
    (w floor lamMax rMax : Int) (steps : List (Int × Int))
    (hBadStep : ∃ pair ∈ steps, pair.1 < 0 ∨ pair.1 > lamMax ∨ pair.2 < -10000 ∨ pair.2 > rMax) :
    boundedBettingTrajectoryLoop w floor lamMax rMax steps ≤ -27000 := by
  induction steps generalizing w with
  | nil =>
    rcases hBadStep with ⟨_, hMem, _⟩
    cases hMem
  | cons hd tl ih =>
    rcases hd with ⟨lam, r⟩
    unfold boundedBettingTrajectoryLoop
    split
    · omega
    · split
      · omega
      · rename_i hNotLam hNotR
        rcases hBadStep with ⟨pair, hMem, hViol⟩
        cases hMem with
        | head =>
          rcases hViol with h | h | h | h <;> omega
        | tail _ hInTl =>
          exact ih (betStepIntSafe w floor lam r) ⟨pair, hInTl, hViol⟩

/-- T17: Fail-closed veto dominance (`<= -27000`) on any domain or step precondition breach. -/
theorem bb_t17_trajectory_gate_fail_closed_veto_dominance
    (w floor lamMax rMax : Int) (steps : List (Int × Int))
    (hBad : (floor < 0 ∨ w < floor ∨ lamMax < 0 ∨ lamMax > 10000 ∨ rMax < 0) ∨
            (∃ pair ∈ steps, pair.1 < 0 ∨ pair.1 > lamMax ∨ pair.2 < -10000 ∨ pair.2 > rMax)) :
    boundedBettingTrajectoryGateBps w floor lamMax rMax steps ≤ -27000 := by
  unfold boundedBettingTrajectoryGateBps
  split
  · omega
  · rename_i hDomOk
    rcases hBad with hDomBad | hStepBad
    · exact False.elim (hDomOk hDomBad)
    · exact traj_loop_veto_on_bad_step w floor lamMax rMax steps hStepBad

/-- T18: Closed-term parity witnesses for hardened D1 guards and D2/D3 multi-step trajectory gate. -/
theorem bb_t18_trajectory_gate_parity_and_d1_d2_witnesses :
    rawGainIntSafe 10000 5000 (-100) = 0 ∧
    rawLossIntSafe (-1) 1 1 = 0 ∧
    betStepIntSafe 1000 2000 5000 (-10000) = 1000 ∧
    boundedBettingTrajectoryGateBps 10000 2000 10000 50000 [(15000, -10000)] = -28000 ∧
    boundedBettingTrajectoryGateBps 10000 2000 10000 50000 [(5000, -10000), (5000, -10001)] = -27000 ∧
    boundedBettingTrajectoryGateBps 10000 2000 10000 50000 [(5000, -10000), (10000, -10000), (5000, 10000)] = 2000 ∧
    boundedBettingTrajectoryGateBps 1000 2000 10000 50000 [] = -30000 := by
  decide

#print axioms bb_t15_safe_gain_loss_nonneg_and_domain_guarded
#print axioms bb_t16_trajectory_gate_valid_preserves_floor_and_nonneg
#print axioms bb_t17_trajectory_gate_fail_closed_veto_dominance
#print axioms bb_t18_trajectory_gate_parity_and_d1_d2_witnesses

end AlpLab.ProofGate.BoundedBettingWealthFloorHardened
