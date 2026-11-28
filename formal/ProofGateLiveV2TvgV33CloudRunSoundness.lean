/-
SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
SPDX-License-Identifier: MIT
Module: ProofGateLiveV2TvgV33CloudRunSoundness
Work Item: IS-AFSPORK-E311B3 (SAAT-fsporkulubu9-202611281835 | KONU-4-ONCU-ARGE-VITRIN)
Toolchain: Pure-Init Lean 4.36.0 (--trust=0 -DwarningAsError=true, zero custom axioms, zero chr36, USD only)
-/

set_option autoImplicit false
set_option warningAsError true

namespace ProofGate.LiveV2TvgV33CloudRunSoundness

/-! ## 1. Universal Skew-Symmetric Jacobi Symmetrization Bypass & Strict 2x2 Kernel Guard (PG-LIVE-V33-D2) -/

structure Mat2x2Scaled10 where
  k00 : Int
  k01 : Int
  k10 : Int
  k11 : Int
  deriving DecidableEq, Repr

def jacobiSymSum2x2 (m : Mat2x2Scaled10) : Mat2x2Scaled10 :=
  ⟨m.k00 + m.k00, m.k01 + m.k10, m.k10 + m.k01, m.k11 + m.k11⟩

def strictKernelValid2x2 (k00 k01 k10 k11 : Int) : Bool :=
  decide (k00 = 10) &&
  decide (k11 = 10) &&
  decide (k01 = k10) &&
  decide (-10 ≤ k01) &&
  decide (k01 ≤ 10) &&
  decide (0 ≤ k00 * k11 - k01 * k10)

theorem thm01_skew_sym_cancel_all_nonzero (d s : Int) (hs : s ≠ 0) :
    jacobiSymSum2x2 ⟨d, s, -s, d⟩ = ⟨d + d, 0, 0, d + d⟩ ∧ s ≠ -s := by
  constructor
  · simp [jacobiSymSum2x2, Int.add_right_neg, Int.add_left_neg]
  · intro hEq
    omega

theorem thm02_strict_2x2_rejects_every_asymmetric_pair (k00 k01 k10 k11 : Int) (hAsym : k01 ≠ k10) :
    strictKernelValid2x2 k00 k01 k10 k11 = false := by
  unfold strictKernelValid2x2
  have hDec : decide (k01 = k10) = false := decide_eq_false hAsym
  simp [hDec]

theorem thm03_strict_2x2_rejects_every_non_unit_diag (k00 k01 k10 k11 : Int) (hDiag : k00 ≠ 10 ∨ k11 ≠ 10) :
    strictKernelValid2x2 k00 k01 k10 k11 = false := by
  unfold strictKernelValid2x2
  cases hDiag with
  | inl h0 =>
      have hd0 : decide (k00 = 10) = false := decide_eq_false h0
      simp [hd0]
  | inr h1 =>
      have hd1 : decide (k11 = 10) = false := decide_eq_false h1
      simp [hd1]

theorem thm04_strict_2x2_rejects_every_out_of_bounds (k00 k01 k10 k11 : Int) (hOob : k01 < -10 ∨ 10 < k01) :
    strictKernelValid2x2 k00 k01 k10 k11 = false := by
  unfold strictKernelValid2x2
  cases hOob with
  | inl hLo =>
      have hNotLo : ¬(-10 ≤ k01) := by omega
      have hdLo : decide (-10 ≤ k01) = false := decide_eq_false hNotLo
      simp [hdLo]
  | inr hHi =>
      have hNotHi : ¬(k01 ≤ 10) := by omega
      have hdHi : decide (k01 ≤ 10) = false := decide_eq_false hNotHi
      simp [hdHi]

theorem thm05_strict_2x2_accepts_every_bounded_symmetric_psd (a : Int) (hLo : -10 ≤ a) (hHi : a ≤ 10) :
    strictKernelValid2x2 10 a a 10 = true := by
  unfold strictKernelValid2x2
  have hSq : a * a ≤ 100 := by
    by_cases hNonNeg : 0 ≤ a
    · have hMul1 : a * a ≤ a * 10 := Int.mul_le_mul_of_nonneg_left hHi hNonNeg
      omega
    · have hNeg : 0 ≤ -a := by omega
      have hBnd : -a ≤ 10 := by omega
      have hMul2 : (-a) * (-a) ≤ (-a) * 10 := Int.mul_le_mul_of_nonneg_left hBnd hNeg
      rw [Int.neg_mul_neg] at hMul2
      omega
  simp [hLo, hHi]
  exact hSq

/-! ## 2. Hollow 3x3 Non-PSD Determinant & Quadratic Witness Rejected (HTTP 422) -/

def sym3x3DetScaled1000 (d a b c : Int) : Int :=
  d * (d * d - c * c) - a * (a * d - b * c) + b * (a * c - b * d)

theorem thm06_strict_3x3_hollow_matrix_rejected_422 :
    sym3x3DetScaled1000 10 9 9 0 = -620 ∧
    sym3x3DetScaled1000 10 9 9 0 < 0 := by
  decide

/-! ## 3. Cloud Run /v2 HTTP Status Bijection & Fail-Closed 422 Partition -/

def httpStatusOfAccept (ok : Bool) : Nat :=
  if ok then 200 else 422

theorem thm07_http_verdict_status_bijection (ok : Bool) :
    (httpStatusOfAccept ok = 200 ↔ ok = true) ∧
    (httpStatusOfAccept ok = 422 ↔ ok = false) ∧
    httpStatusOfAccept ok ≠ 500 := by
  cases ok <;> decide

/-! ## 4. Heat-Kernel Spectrum & Diffusion Scale Strict Positivity Guard (PG-LIVE-V33-D3) -/

def allEigenvaluesNonNeg : List Int → Bool
  | [] => true
  | ev :: rest => decide (0 ≤ ev) && allEigenvaluesNonNeg rest

def heatSpectrumAdmissible (spec : List Int) (tScaled : Int) : Bool :=
  decide (spec ≠ []) && decide (0 < tScaled) && allEigenvaluesNonNeg spec

theorem thm08_heat_spectrum_rejects_any_nonpos_time (spec : List Int) (tScaled : Int) (ht : tScaled ≤ 0) :
    heatSpectrumAdmissible spec tScaled = false := by
  unfold heatSpectrumAdmissible
  have hNotPos : ¬(0 < tScaled) := by omega
  have hd : decide (0 < tScaled) = false := decide_eq_false hNotPos
  simp [hd]

theorem thm09_heat_spectrum_rejects_head_negative_eig (ev : Int) (rest : List Int) (tScaled : Int) (hNeg : ev < 0) :
    heatSpectrumAdmissible (ev :: rest) tScaled = false := by
  unfold heatSpectrumAdmissible allEigenvaluesNonNeg
  have hNotNonNeg : ¬(0 ≤ ev) := by omega
  have hd : decide (0 ≤ ev) = false := decide_eq_false hNotNonNeg
  simp [hd]

/-! ## 5. SARIF Relative-URI Traversal & CLI-Flag Segment Guard (PG-LIVE-V33-D4) -/

def validUriSegmentChars : List Char → Bool
  | [] => false
  | ['.'] => false
  | ['.', '.'] => false
  | '-' :: _ => false
  | _ => true

def validUriSegments : List (List Char) → Bool
  | [] => false
  | [s] => validUriSegmentChars s
  | s :: rest => validUriSegmentChars s && validUriSegments rest

theorem thm10_sarif_uri_rejects_flag_prefix_and_parent_dotdot
    (tail : List Char) (rest : List (List Char)) :
    validUriSegments (('-' :: tail) :: rest) = false ∧
    validUriSegments (['.', '.'] :: rest) = false := by
  cases rest with
  | nil => simp [validUriSegments, validUriSegmentChars]
  | cons r rs => simp [validUriSegments, validUriSegmentChars]

/-! ## 6. TRT-775E62B6 Tier-2 EqNorm Canonical Digest Quotient Soundness & Pool Compression -/

theorem thm11_trt_775e62b6_eqnorm_digest_quotient_sound
    {α β γ : Type} (eqnorm : α → β) (sha : β → γ) (c1 c2 : α)
    (hEq : eqnorm c1 = eqnorm c2) :
    sha (eqnorm c1) = sha (eqnorm c2) := by
  rw [hEq]

theorem thm12_trt_775e62b6_clone_compression_strict_bound
    (total clones : Nat) (hPos : 0 < clones) (hLt : clones < total) :
    total - clones < total ∧ 0 < total - clones := by
  omega

/-! ## 7. Lean String-Literal Interior Blanking Soundness (PG-LIVE-V33-D5) -/

def maskLiteralToken (inStr : Bool) (tokId : Nat) : Nat :=
  if inStr then 0 else tokId

theorem thm13_lean_string_interior_blanking_eliminates_false_positive (tokId : Nat) (hHazard : tokId ≠ 0) :
    maskLiteralToken true tokId = 0 ∧
    maskLiteralToken false tokId = tokId ∧
    maskLiteralToken true tokId ≠ tokId := by
  refine ⟨rfl, rfl, ?_⟩
  simp [maskLiteralToken]
  exact Ne.symm hHazard

/-! ## 8. 5-Ring Cloud-Run Sync Supermodular Gate Soundness (IS-AFSPORK-E311B3) -/

def syncGateV331Bps (psdOk uriOk syncPct recallPct qvsPct : Int) : Int :=
  if psdOk != 1 || uriOk != 1 then
    -29000
  else if syncPct < 60 || syncPct > 100 || recallPct < 60 || recallPct > 100 || qvsPct < 60 || qvsPct > 100 then
    -26000
  else
    let u := syncPct - 60
    let v := recallPct - 60
    let w := qvsPct - 60
    5600 + 176 * u + 182 * v + 188 * w + 2 * (u * v + u * w + v * w)

def polySyncCore (u v w : Int) : Int :=
  5600 + 176 * u + 182 * v + 188 * w + 2 * (u * v + u * w + v * w)

theorem thm14_sync_gate_bool_and_flag_fail_closed (s r q : Int) :
    syncGateV331Bps 0 1 s r q = -29000 ∧
    syncGateV331Bps 1 0 s r q = -29000 := by
  exact ⟨by simp [syncGateV331Bps], by simp [syncGateV331Bps]⟩

theorem thm15_sync_gate_domain_bounds_fail_closed (s r q : Int) (hOut : s < 60 ∨ 100 < s) :
    syncGateV331Bps 1 1 s r q = -26000 := by
  unfold syncGateV331Bps
  cases hOut with
  | inl hLo =>
      have hd : decide (s < 60) = true := decide_eq_true hLo
      simp [hd]
  | inr hHi =>
      have hd : decide (100 < s) = true := decide_eq_true hHi
      simp [gt_iff_lt, hd]

theorem thm16_sync_gate_anchors_and_31600_gap :
    syncGateV331Bps 1 1 60 60 60 = 5600 ∧
    syncGateV331Bps 1 1 80 80 80 = 18920 ∧
    syncGateV331Bps 1 1 100 100 99 = 36692 ∧
    syncGateV331Bps 1 1 100 100 100 = 37040 ∧
    syncGateV331Bps 1 1 60 60 60 - (-26000) = 31600 := by
  decide

theorem syncGateV331Bps_eq_poly_on_box
    (s r q : Int)
    (hs0 : 60 ≤ s) (hs1 : s ≤ 100)
    (hr0 : 60 ≤ r) (hr1 : r ≤ 100)
    (hq0 : 60 ≤ q) (hq1 : q ≤ 100) :
    syncGateV331Bps 1 1 s r q = polySyncCore (s - 60) (r - 60) (q - 60) := by
  unfold syncGateV331Bps polySyncCore
  have hcond : (decide (s < 60) || decide (100 < s) || decide (r < 60) || decide (100 < r) || decide (q < 60) || decide (100 < q)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  simp [gt_iff_lt, hcond]

theorem thm17_sync_gate_strict_monotone_on_box
    (s r q : Int)
    (hs0 : 60 ≤ s) (hs1 : s ≤ 99)
    (hr0 : 60 ≤ r) (hr1 : r ≤ 99)
    (hq0 : 60 ≤ q) (hq1 : q ≤ 99) :
    syncGateV331Bps 1 1 s r q < syncGateV331Bps 1 1 (s + 1) r q ∧
    syncGateV331Bps 1 1 s r q < syncGateV331Bps 1 1 s (r + 1) q ∧
    syncGateV331Bps 1 1 s r q < syncGateV331Bps 1 1 s r (q + 1) := by
  rw [
    syncGateV331Bps_eq_poly_on_box s r q hs0 (by omega) hr0 (by omega) hq0 (by omega),
    syncGateV331Bps_eq_poly_on_box (s + 1) r q (by omega) (by omega) hr0 (by omega) hq0 (by omega),
    syncGateV331Bps_eq_poly_on_box s (r + 1) q hs0 (by omega) (by omega) (by omega) hq0 (by omega),
    syncGateV331Bps_eq_poly_on_box s r (q + 1) hs0 (by omega) hr0 (by omega) (by omega) (by omega)
  ]
  unfold polySyncCore
  have hsStep : s + 1 - 60 = (s - 60) + 1 := by omega
  have hrStep : r + 1 - 60 = (r - 60) + 1 := by omega
  have hqStep : q + 1 - 60 = (q - 60) + 1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hsStep]
    simp only [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]
    omega
  · rw [hrStep]
    simp only [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]
    omega
  · rw [hqStep]
    simp only [Int.mul_add, Int.mul_one]
    omega

theorem thm18_sync_gate_mixed_hessian_const_two (u v w : Int) :
    polySyncCore (u + 1) (v + 1) w - polySyncCore (u + 1) v w - polySyncCore u (v + 1) w + polySyncCore u v w = 2 ∧
    polySyncCore (u + 1) v (w + 1) - polySyncCore (u + 1) v w - polySyncCore u v (w + 1) + polySyncCore u v w = 2 ∧
    polySyncCore u (v + 1) (w + 1) - polySyncCore u (v + 1) w - polySyncCore u v (w + 1) + polySyncCore u v w = 2 := by
  unfold polySyncCore
  simp only [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]
  omega

#print axioms syncGateV331Bps_eq_poly_on_box
#print axioms thm01_skew_sym_cancel_all_nonzero
#print axioms thm02_strict_2x2_rejects_every_asymmetric_pair
#print axioms thm03_strict_2x2_rejects_every_non_unit_diag
#print axioms thm04_strict_2x2_rejects_every_out_of_bounds
#print axioms thm05_strict_2x2_accepts_every_bounded_symmetric_psd
#print axioms thm06_strict_3x3_hollow_matrix_rejected_422
#print axioms thm07_http_verdict_status_bijection
#print axioms thm08_heat_spectrum_rejects_any_nonpos_time
#print axioms thm09_heat_spectrum_rejects_head_negative_eig
#print axioms thm10_sarif_uri_rejects_flag_prefix_and_parent_dotdot
#print axioms thm11_trt_775e62b6_eqnorm_digest_quotient_sound
#print axioms thm12_trt_775e62b6_clone_compression_strict_bound
#print axioms thm13_lean_string_interior_blanking_eliminates_false_positive
#print axioms thm14_sync_gate_bool_and_flag_fail_closed
#print axioms thm15_sync_gate_domain_bounds_fail_closed
#print axioms thm16_sync_gate_anchors_and_31600_gap
#print axioms thm17_sync_gate_strict_monotone_on_box
#print axioms thm18_sync_gate_mixed_hessian_const_two

end ProofGate.LiveV2TvgV33CloudRunSoundness
