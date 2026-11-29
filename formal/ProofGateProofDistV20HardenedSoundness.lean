set_option autoImplicit false
set_option warningAsError true

namespace ProofGateProofDistV20Hardened

/-- PDIST-V2-D1: Fail-closed quotient Jaccard numerator in bps (0 when either primitive closure is empty). -/
def failClosedQuotientDistBps (cardA cardB interAB : Nat) : Nat :=
  if cardA == 0 || cardB == 0 then 0
  else
    let unionAB := cardA + cardB - interAB
    if unionAB == 0 then 0
    else ((unionAB - interAB) * 10000) / unionAB

/-- Theorem 1 (D1 closure): Right-empty/ghost primitive quotient closure yields 0 distinctness (never 10000 bps). -/
theorem d1_empty_quotient_zero_dist_right (cardA interAB : Nat) :
    failClosedQuotientDistBps cardA 0 interAB = 0 := by
  unfold failClosedQuotientDistBps
  cases cardA <;> rfl

/-- Theorem 2 (D1 closure): Left-empty primitive quotient closure yields 0 distinctness. -/
theorem d1_empty_quotient_zero_dist_left (cardB interAB : Nat) :
    failClosedQuotientDistBps 0 cardB interAB = 0 := by
  unfold failClosedQuotientDistBps
  rfl

/-- PDIST-V2-D1: Candidate admissibility guard rejects empty primitive closures, unverified nodes, or cycles. -/
def candidateAdmissibleD1 (primCount : Nat) (hasUnverifiedNode hasCycle hasGoalCirc : Bool) : Bool :=
  decide (1 <= primCount) && !hasUnverifiedNode && !hasCycle && !hasGoalCirc

/-- Theorem 3 (D1 closure): Any unverified node, dependency cycle, or zero primitive count forces rejection. -/
theorem d1_unverified_or_cycle_rejected (primCount : Nat) (hasGoalCirc : Bool) :
    candidateAdmissibleD1 primCount true false hasGoalCirc = false /\
    candidateAdmissibleD1 primCount false true hasGoalCirc = false /\
    candidateAdmissibleD1 0 false false false = false := by
  unfold candidateAdmissibleD1
  refine ⟨?_, ?_, ?_⟩
  · simp
  · simp
  · decide

/-- PDIST-V2-D2: Disguised-proof selection guard requires both min_dist and max_wedge bounds. -/
def distinctAndOrbitIndependent (distBps wedgeBps minDistBps maxWedgeBps : Nat) : Bool :=
  decide (minDistBps <= distBps) && decide (wedgeBps <= maxWedgeBps)

/-- Theorem 4 (D2 closure): High disguised-proof wedge (> maxWedgeBps) is rejected even if distBps = 10000. -/
theorem d2_disguised_clone_rejected (minDistBps maxWedgeBps wedgeBps : Nat)
    (hWedge : maxWedgeBps < wedgeBps) :
    distinctAndOrbitIndependent 10000 wedgeBps minDistBps maxWedgeBps = false := by
  unfold distinctAndOrbitIndependent
  have hNot : ¬ (wedgeBps <= maxWedgeBps) := Nat.not_le_of_gt hWedge
  simp [hNot]

/-- Theorem 5 (D2 closure): Truncated orbit prefix incurs positive length-mismatch penalty. -/
def penalizedOrbitMismatchNum (mismatches overlapLen maxLen : Nat) : Nat :=
  mismatches + (maxLen - overlapLen)

theorem d2_truncated_prefix_positive_penalty (overlapLen maxLen : Nat)
    (hLt : overlapLen < maxLen) :
    0 < penalizedOrbitMismatchNum 0 overlapLen maxLen := by
  unfold penalizedOrbitMismatchNum
  omega

/-- PDIST-V2-D3: Topological DAG admission requires every ancestor to exist with strictly smaller admission order. -/
def dagAncestorOrderValid (parentOrder childOrder : Nat) (parentVerified : Bool) : Bool :=
  parentVerified && decide (parentOrder < childOrder)

/-- Theorem 6 (D3 closure): No 2-cycle (A -> B and B -> A) can ever be admitted under topological ancestor order. -/
theorem d3_no_two_cycle_cache_pinning (orderA orderB : Nat) (verA verB : Bool)
    (hAB : dagAncestorOrderValid orderA orderB verA = true) :
    dagAncestorOrderValid orderB orderA verB = false := by
  unfold dagAncestorOrderValid at *
  cases verA with
  | false => contradiction
  | true =>
    simp at hAB
    have hNot : ¬ (orderB < orderA) := by omega
    cases verB <;> simp [hNot]

/-- Theorem 7 (D3 closure): Exact integer microsecond compute_us rejects any non-zero tamper delta. -/
def microsecondMacMatches (signedUs wireUs : Nat) : Bool :=
  decide (signedUs = wireUs)

theorem d3_microsecond_wiggle_rejected (signedUs deltaUs : Nat) (hPos : 0 < deltaUs) :
    microsecondMacMatches signedUs (signedUs + deltaUs) = false := by
  unfold microsecondMacMatches
  simp
  omega

/-- PDIST-V2-D4: Reserve-bounded micro-quota safe cap. -/
def validReserveBps (r : Int) : Bool :=
  decide (0 <= r) && decide (r < 10000)

def safeCapMicro (limitMicro reserveBps : Int) : Int :=
  if decide (0 < limitMicro) && validReserveBps reserveBps then
    (limitMicro * (10000 - reserveBps)) / 10000
  else
    0

/-- Theorem 8 (D4 closure): Negative reserve_bps fails closed to 0 safe capacity. -/
theorem d4_negative_reserve_fails_closed (limitMicro reserveBps : Int)
    (hNeg : reserveBps < 0) :
    safeCapMicro limitMicro reserveBps = 0 := by
  unfold safeCapMicro validReserveBps
  have h : decide (0 <= reserveBps) = false := by simp; omega
  simp [h]

/-- Theorem 9 (D4 closure): Reserve_bps >= 10000 fails closed to 0 safe capacity. -/
theorem d4_overflow_reserve_fails_closed (limitMicro reserveBps : Int)
    (hHigh : 10000 <= reserveBps) :
    safeCapMicro limitMicro reserveBps = 0 := by
  unfold safeCapMicro validReserveBps
  have h : decide (reserveBps < 10000) = false := by simp; omega
  simp [h]

/-- PDIST-V2-D5: Multi-pass SARIF URI & KURAL-3 validator model. -/
def sarifUriSafeD5 (hasScheme hasTraversal hasControl hasChr36 isEmpty : Bool) : Bool :=
  !hasScheme && !hasTraversal && !hasControl && !hasChr36 && !isEmpty

/-- Theorem 10 (D5 closure): Any scheme, traversal, control char, or literal chr(36) rejects the SARIF URI. -/
theorem d5_sarif_uri_rejects_all_escapes (a b c d : Bool) :
    sarifUriSafeD5 true a b c d = false /\
    sarifUriSafeD5 a true b c d = false /\
    sarifUriSafeD5 a b true c d = false /\
    sarifUriSafeD5 a b c true d = false := by
  unfold sarifUriSafeD5
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- PDIST-V2-D6: 5-Ring Supermodular Gate matching Python proofgate_pdist_v20_hardened_singleton_gate_bps. -/
def proofgatePdistV20HardenedGateBps (a b c d e : Int) : Int :=
  if a < 0 || a > 100 || b < 0 || b > 100 || c < 0 || c > 100 || d < 0 || d > 100 || e < 0 || e > 100 then
    -29000
  else if a < 60 || b < 60 || c < 60 || d < 60 || e < 60 then
    -26000
  else
    let da := a - 60
    let db := b - 60
    let dc := c - 60
    let dd := d - 60
    let de := e - 60
    4900
      + 165 * da + 160 * db + 155 * dc + 152 * dd + 150 * de
      + 2 * (da * db + db * dc + dc * dd + dd * de + de * da)

private theorem mul_le_1600 (x y : Int) (hx : 0 <= x ∧ x <= 40) (hy : 0 <= y ∧ y <= 40) :
    x * y <= 1600 := by
  have h1 : 0 <= (40 - x) * 40 := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 <= x * (40 - y) := Int.mul_nonneg (by omega) (by omega)
  rw [Int.sub_mul] at h1
  rw [Int.mul_sub] at h2
  omega

/-- Theorem 11 (D6 Ring 2): Out-of-domain cache value returns -29000 bps. -/
theorem gate_ood_reject (a b c d e : Int)
    (h : a < 0 || a > 100 || b < 0 || b > 100 || c < 0 || c > 100 || d < 0 || d > 100 || e < 0 || e > 100) :
    proofgatePdistV20HardenedGateBps a b c d e = -29000 := by
  unfold proofgatePdistV20HardenedGateBps
  simp [h]

/-- Theorem 12 (D6 Ring 3): Below-floor value in [0..59] returns -26000 bps. -/
theorem gate_floor_reject (a b c d e : Int)
    (hdom : 0 <= a ∧ a <= 100 ∧ 0 <= b ∧ b <= 100 ∧ 0 <= c ∧ c <= 100 ∧ 0 <= d ∧ d <= 100 ∧ 0 <= e ∧ e <= 100)
    (hfl : a < 60 ∨ b < 60 ∨ c < 60 ∨ d < 60 ∨ e < 60) :
    proofgatePdistV20HardenedGateBps a b c d e = -26000 := by
  unfold proofgatePdistV20HardenedGateBps
  have h1 : (a < 0 || a > 100 || b < 0 || b > 100 || c < 0 || c > 100 || d < 0 || d > 100 || e < 0 || e > 100) = false := by
    simp; omega
  have h2 : (a < 60 || b < 60 || c < 60 || d < 60 || e < 60) = true := by
    simp; omega
  simp [h1, h2]

/-- Theorem 13 (D6 Lower Bound): Every valid vector in [60..100]^5 scores >= 4900 bps. -/
theorem gate_pass_lower_bound (a b c d e : Int)
    (ha : 60 <= a ∧ a <= 100) (hb : 60 <= b ∧ b <= 100) (hc : 60 <= c ∧ c <= 100)
    (hd : 60 <= d ∧ d <= 100) (he : 60 <= e ∧ e <= 100) :
    4900 <= proofgatePdistV20HardenedGateBps a b c d e := by
  unfold proofgatePdistV20HardenedGateBps
  have h1 : (a < 0 || a > 100 || b < 0 || b > 100 || c < 0 || c > 100 || d < 0 || d > 100 || e < 0 || e > 100) = false := by
    simp; omega
  have h2 : (a < 60 || b < 60 || c < 60 || d < 60 || e < 60) = false := by
    simp; omega
  simp [h1, h2]
  have hab : 0 <= (a - 60) * (b - 60) := Int.mul_nonneg (by omega) (by omega)
  have hbc : 0 <= (b - 60) * (c - 60) := Int.mul_nonneg (by omega) (by omega)
  have hcd : 0 <= (c - 60) * (d - 60) := Int.mul_nonneg (by omega) (by omega)
  have hde : 0 <= (d - 60) * (e - 60) := Int.mul_nonneg (by omega) (by omega)
  have hea : 0 <= (e - 60) * (a - 60) := Int.mul_nonneg (by omega) (by omega)
  omega

/-- Theorem 14 (D6 Upper Bound): Every valid vector in [60..100]^5 scores <= 52180 bps. -/
theorem gate_pass_upper_bound (a b c d e : Int)
    (ha : 60 <= a ∧ a <= 100) (hb : 60 <= b ∧ b <= 100) (hc : 60 <= c ∧ c <= 100)
    (hd : 60 <= d ∧ d <= 100) (he : 60 <= e ∧ e <= 100) :
    proofgatePdistV20HardenedGateBps a b c d e <= 52180 := by
  unfold proofgatePdistV20HardenedGateBps
  have h1 : (a < 0 || a > 100 || b < 0 || b > 100 || c < 0 || c > 100 || d < 0 || d > 100 || e < 0 || e > 100) = false := by
    simp; omega
  have h2 : (a < 60 || b < 60 || c < 60 || d < 60 || e < 60) = false := by
    simp; omega
  simp [h1, h2]
  have hab : (a - 60) * (b - 60) <= 1600 := mul_le_1600 (a - 60) (b - 60) (by omega) (by omega)
  have hbc : (b - 60) * (c - 60) <= 1600 := mul_le_1600 (b - 60) (c - 60) (by omega) (by omega)
  have hcd : (c - 60) * (d - 60) <= 1600 := mul_le_1600 (c - 60) (d - 60) (by omega) (by omega)
  have hde : (d - 60) * (e - 60) <= 1600 := mul_le_1600 (d - 60) (e - 60) (by omega) (by omega)
  have hea : (e - 60) * (a - 60) <= 1600 := mul_le_1600 (e - 60) (a - 60) (by omega) (by omega)
  omega

/-- Theorem 15 (D6 Separation Gap): Minimum pass minus maximum rejection equals 30,900 bps. -/
theorem gate_separation_gap :
    proofgatePdistV20HardenedGateBps 60 60 60 60 60 - proofgatePdistV20HardenedGateBps 59 100 100 100 100 = 30900 := by
  decide

/-- Theorem 16 (D6 Strict Unit Step): Unit increase in slot a yields >= +165 bps (0 plateaus). -/
theorem gate_strict_unit_step_a (a b c d e : Int)
    (ha : 60 <= a ∧ a < 100) (hb : 60 <= b ∧ b <= 100) (hc : 60 <= c ∧ c <= 100)
    (hd : 60 <= d ∧ d <= 100) (he : 60 <= e ∧ e <= 100) :
    proofgatePdistV20HardenedGateBps (a + 1) b c d e - proofgatePdistV20HardenedGateBps a b c d e >= 165 := by
  unfold proofgatePdistV20HardenedGateBps
  have h1 : (a + 1 < 0 || a + 1 > 100 || b < 0 || b > 100 || c < 0 || c > 100 || d < 0 || d > 100 || e < 0 || e > 100) = false := by
    simp; omega
  have h2 : (a + 1 < 60 || b < 60 || c < 60 || d < 60 || e < 60) = false := by
    simp; omega
  have h3 : (a < 0 || a > 100 || b < 0 || b > 100 || c < 0 || c > 100 || d < 0 || d > 100 || e < 0 || e > 100) = false := by
    simp; omega
  have h4 : (a < 60 || b < 60 || c < 60 || d < 60 || e < 60) = false := by
    simp; omega
  simp [h1, h2, h3, h4]
  have hdiff1 : (a + 1 - 60) * (b - 60) - (a - 60) * (b - 60) = b - 60 := by
    rw [← Int.sub_mul]; omega
  have hdiff2 : (e - 60) * (a + 1 - 60) - (e - 60) * (a - 60) = e - 60 := by
    rw [← Int.mul_sub]; omega
  omega

/-- Theorem 17 (D6 Supermodular Hessian AB): Mixed second difference in (a, b) is identically +2. -/
theorem gate_hessian_ab (a b c d e : Int)
    (ha : 60 <= a ∧ a < 100) (hb : 60 <= b ∧ b < 100) (hc : 60 <= c ∧ c <= 100)
    (hd : 60 <= d ∧ d <= 100) (he : 60 <= e ∧ e <= 100) :
    proofgatePdistV20HardenedGateBps (a + 1) (b + 1) c d e
      - proofgatePdistV20HardenedGateBps (a + 1) b c d e
      - proofgatePdistV20HardenedGateBps a (b + 1) c d e
      + proofgatePdistV20HardenedGateBps a b c d e = 2 := by
  unfold proofgatePdistV20HardenedGateBps
  have h1 : (a + 1 < 0 || a + 1 > 100 || b + 1 < 0 || b + 1 > 100 || c < 0 || c > 100 || d < 0 || d > 100 || e < 0 || e > 100) = false := by simp; omega
  have h2 : (a + 1 < 60 || b + 1 < 60 || c < 60 || d < 60 || e < 60) = false := by simp; omega
  have h3 : (a + 1 < 0 || a + 1 > 100 || b < 0 || b > 100 || c < 0 || c > 100 || d < 0 || d > 100 || e < 0 || e > 100) = false := by simp; omega
  have h4 : (a + 1 < 60 || b < 60 || c < 60 || d < 60 || e < 60) = false := by simp; omega
  have h5 : (a < 0 || a > 100 || b + 1 < 0 || b + 1 > 100 || c < 0 || c > 100 || d < 0 || d > 100 || e < 0 || e > 100) = false := by simp; omega
  have h6 : (a < 60 || b + 1 < 60 || c < 60 || d < 60 || e < 60) = false := by simp; omega
  have h7 : (a < 0 || a > 100 || b < 0 || b > 100 || c < 0 || c > 100 || d < 0 || d > 100 || e < 0 || e > 100) = false := by simp; omega
  have h8 : (a < 60 || b < 60 || c < 60 || d < 60 || e < 60) = false := by simp; omega
  simp [h1, h2, h3, h4, h5, h6, h7, h8]
  have e1 : (a + 1 - 60) * (b + 1 - 60) - (a + 1 - 60) * (b - 60) = a + 1 - 60 := by
    rw [← Int.mul_sub]; omega
  have e2 : (a - 60) * (b + 1 - 60) - (a - 60) * (b - 60) = a - 60 := by
    rw [← Int.mul_sub]; omega
  have e3 : (b + 1 - 60) * (c - 60) - (b - 60) * (c - 60) = c - 60 := by
    rw [← Int.sub_mul]; omega
  have e4 : (e - 60) * (a + 1 - 60) - (e - 60) * (a - 60) = e - 60 := by
    rw [← Int.mul_sub]; omega
  omega

/-- Theorem 18 (D6 Witness Lock-80): (80,80,80,80,80) = 24540 bps. -/
theorem gate_witness_lock80 :
    proofgatePdistV20HardenedGateBps 80 80 80 80 80 = 24540 := by
  decide

/-- Theorem 19 (D6 Witness Live Benchmark): (95,96,98,95,100) = 47161 bps. -/
theorem gate_witness_live_bench :
    proofgatePdistV20HardenedGateBps 95 96 98 95 100 = 47161 := by
  decide

/-- Theorem 20 (D6 Witness Maximum): (100,100,100,100,100) = 52180 bps. -/
theorem gate_witness_max :
    proofgatePdistV20HardenedGateBps 100 100 100 100 100 = 52180 := by
  decide

-- ============================================================================
-- PDIST-V21-E1..E6 Hardening & KONU-4 Schur-Vendi 6-Ring Gate (Theorems 21..26)
-- ============================================================================

/-- PDIST-V21-E1: Strict positive target_k, min_distinct, and positive min_dist_bps guard. -/
def validDistinctConfigE1 (targetK minDistinct minDistBps maxWedgeBps : Int) (isBoolFlag : Bool) : Bool :=
  !isBoolFlag
    && decide (1 <= targetK)
    && decide (1 <= minDistinct)
    && decide (0 < minDistBps)
    && decide (minDistBps <= 10000)
    && decide (0 <= maxWedgeBps)
    && decide (maxWedgeBps <= 10000)

/-- Theorem 21 (E1 closure): Boolean k, zero/negative k, zero min_distinct, or non-positive min_dist fails closed. -/
theorem e1_zero_or_nonpos_k_rejected (k md mdist mwedge : Int) :
    validDistinctConfigE1 k md mdist mwedge true = false /\
    validDistinctConfigE1 0 md mdist mwedge false = false /\
    validDistinctConfigE1 k 0 mdist mwedge false = false /\
    validDistinctConfigE1 k md 0 mwedge false = false := by
  unfold validDistinctConfigE1
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp
  · simp

/-- PDIST-V21-E2: Exact 5x-scaled tail-shift similarity on the 4 prime orbits
    O0=[2,3,5,7,11], O1=[5,7,11,13,17], O2=[7,11,13,17,19], O3=[2,3,5,7] (max_shift=2, min_overlap=3). -/
def shiftSimMatrix5x (i j : Fin 4) : Int :=
  match i.val, j.val with
  | 0, 0 => 5 | 0, 1 => 3 | 0, 2 => 0 | 0, 3 => 4
  | 1, 0 => 3 | 1, 1 => 5 | 1, 2 => 4 | 1, 3 => 0
  | 2, 0 => 0 | 2, 1 => 4 | 2, 2 => 5 | 2, 3 => 0
  | 3, 0 => 4 | 3, 1 => 0 | 3, 2 => 0 | 3, 3 => 5
  | _, _ => 0

def quadForm4 (M : Fin 4 -> Fin 4 -> Int) (v0 v1 v2 v3 : Int) : Int :=
  let vs : Fin 4 -> Int := fun idx =>
    match idx.val with
    | 0 => v0 | 1 => v1 | 2 => v2 | _ => v3
  (List.finRange 4).foldl (fun acc i =>
    acc + (List.finRange 4).foldl (fun inner j => inner + vs i * M i j * vs j) 0) 0

/-- Theorem 22 (E2 Non-PSD Counterexample): Tail-shift orbit similarity has negative quadratic form -6 < 0
    at witness v = (-2, 2, -1, 1), proving 1 - d_shift is NOT a valid PSD Vendi kernel. -/
theorem e2_shift_similarity_not_psd :
    quadForm4 shiftSimMatrix5x (-2) 2 (-1) 1 = -6 /\ quadForm4 shiftSimMatrix5x (-2) 2 (-1) 1 < 0 := by
  decide

/-- PDIST-V21-E3: Atomic dry-run cache admission preserves store count and performs 0 evictions on capacity failure. -/
def atomicDryRunCacheAdmit (storeCount usedBytes evictableCount evictableBytes incomingBytes maxBytes : Nat) :
    Nat × Nat × Bool :=
  if incomingBytes > maxBytes then
    (storeCount, 0, false)
  else if usedBytes + incomingBytes <= maxBytes then
    (storeCount + 1, 0, true)
  else if usedBytes - evictableBytes + incomingBytes <= maxBytes then
    (storeCount - evictableCount + 1, evictableCount, true)
  else
    (storeCount, 0, false)

/-- Theorem 23 (E3 closure): Failed admission due to protected ancestor byte pressure performs 0 evictions. -/
theorem e3_atomic_dryrun_eviction_preserves_store
    (storeCount usedBytes evictableCount evictableBytes incomingBytes maxBytes : Nat)
    (hOver1 : maxBytes < usedBytes + incomingBytes)
    (hOver2 : maxBytes < usedBytes - evictableBytes + incomingBytes) :
    atomicDryRunCacheAdmit storeCount usedBytes evictableCount evictableBytes incomingBytes maxBytes =
      (storeCount, 0, false) := by
  unfold atomicDryRunCacheAdmit
  by_cases hBig : incomingBytes > maxBytes
  · simp [hBig]
  · have h1 : ¬ (usedBytes + incomingBytes <= maxBytes) := Nat.not_le_of_gt hOver1
    have h2 : ¬ (usedBytes - evictableBytes + incomingBytes <= maxBytes) := Nat.not_le_of_gt hOver2
    simp [hBig, h1, h2]

/-- PDIST-V21-E4: Goal-circularity-guarded quotient Jaccard in bps returns 0 if either proof is goal-circular. -/
def hardenedQuotientDistBpsE4 (cardA cardB interAB : Nat) (circA circB : Bool) : Nat :=
  if circA || circB then 0
  else failClosedQuotientDistBps cardA cardB interAB

/-- Theorem 24 (E4 closure): Any goal-circular citation proof receives 0 conceptual novelty on both sides. -/
theorem e4_goal_circular_quotient_zero (cardA cardB interAB : Nat) (b : Bool) :
    hardenedQuotientDistBpsE4 cardA cardB interAB true b = 0 /\
    hardenedQuotientDistBpsE4 cardA cardB interAB b true = 0 := by
  unfold hardenedQuotientDistBpsE4
  cases b <;> simp

/-- PDIST-V21-E6: 6-Ring Cyclic Supermodular Gate adding the 6th KONU-4 Schur-PSD Vendi qVS_2 ring. -/
def proofgatePdistV21SixRingGateBps (a b c d e f : Int) : Int :=
  if a < 0 || a > 100 || b < 0 || b > 100 || c < 0 || c > 100 || d < 0 || d > 100 || e < 0 || e > 100 || f < 0 || f > 100 then
    -30000
  else if a < 60 || b < 60 || c < 60 || d < 60 || e < 60 || f < 60 then
    -27000
  else
    let da := a - 60
    let db := b - 60
    let dc := c - 60
    let dd := d - 60
    let de := e - 60
    let df := f - 60
    5800
      + 170 * da + 166 * db + 162 * dc + 158 * dd + 154 * de + 152 * df
      + 2 * (da * db + db * dc + dc * dd + dd * de + de * df + df * da)

/-- Theorem 25 (E6 6-Ring Lower Bound & 32,800 bps Cliff): [60..100]^6 >= 5800 bps and cliff = 32800 bps. -/
theorem e6_v21_6ring_lower_and_separation (a b c d e f : Int)
    (ha : 60 <= a ∧ a <= 100) (hb : 60 <= b ∧ b <= 100) (hc : 60 <= c ∧ c <= 100)
    (hd : 60 <= d ∧ d <= 100) (he : 60 <= e ∧ e <= 100) (hf : 60 <= f ∧ f <= 100) :
    5800 <= proofgatePdistV21SixRingGateBps a b c d e f /\
    proofgatePdistV21SixRingGateBps 60 60 60 60 60 60 - proofgatePdistV21SixRingGateBps 59 100 100 100 100 100 = 32800 := by
  refine ⟨?_, by decide⟩
  unfold proofgatePdistV21SixRingGateBps
  have h1 : (a < 0 || a > 100 || b < 0 || b > 100 || c < 0 || c > 100 || d < 0 || d > 100 || e < 0 || e > 100 || f < 0 || f > 100) = false := by
    simp; omega
  have h2 : (a < 60 || b < 60 || c < 60 || d < 60 || e < 60 || f < 60) = false := by
    simp; omega
  simp [h1, h2]
  have hab : 0 <= (a - 60) * (b - 60) := Int.mul_nonneg (by omega) (by omega)
  have hbc : 0 <= (b - 60) * (c - 60) := Int.mul_nonneg (by omega) (by omega)
  have hcd : 0 <= (c - 60) * (d - 60) := Int.mul_nonneg (by omega) (by omega)
  have hde : 0 <= (d - 60) * (e - 60) := Int.mul_nonneg (by omega) (by omega)
  have hef : 0 <= (e - 60) * (f - 60) := Int.mul_nonneg (by omega) (by omega)
  have hfa : 0 <= (f - 60) * (a - 60) := Int.mul_nonneg (by omega) (by omega)
  omega

/-- Theorem 26 (E6 Cyclic Vendi Coupling Hessian EF): Mixed second difference in (e, f) equals +2 bps. -/
theorem e6_v21_6ring_cyclic_hessian_ef (a b c d e f : Int)
    (ha : 60 <= a ∧ a <= 100) (hb : 60 <= b ∧ b <= 100) (hc : 60 <= c ∧ c <= 100)
    (hd : 60 <= d ∧ d <= 100) (he : 60 <= e ∧ e < 100) (hf : 60 <= f ∧ f < 100) :
    proofgatePdistV21SixRingGateBps a b c d (e + 1) (f + 1)
      - proofgatePdistV21SixRingGateBps a b c d (e + 1) f
      - proofgatePdistV21SixRingGateBps a b c d e (f + 1)
      + proofgatePdistV21SixRingGateBps a b c d e f = 2 := by
  unfold proofgatePdistV21SixRingGateBps
  have h1 : (a < 0 || a > 100 || b < 0 || b > 100 || c < 0 || c > 100 || d < 0 || d > 100 || e + 1 < 0 || e + 1 > 100 || f + 1 < 0 || f + 1 > 100) = false := by simp; omega
  have h2 : (a < 60 || b < 60 || c < 60 || d < 60 || e + 1 < 60 || f + 1 < 60) = false := by simp; omega
  have h3 : (a < 0 || a > 100 || b < 0 || b > 100 || c < 0 || c > 100 || d < 0 || d > 100 || e + 1 < 0 || e + 1 > 100 || f < 0 || f > 100) = false := by simp; omega
  have h4 : (a < 60 || b < 60 || c < 60 || d < 60 || e + 1 < 60 || f < 60) = false := by simp; omega
  have h5 : (a < 0 || a > 100 || b < 0 || b > 100 || c < 0 || c > 100 || d < 0 || d > 100 || e < 0 || e > 100 || f + 1 < 0 || f + 1 > 100) = false := by simp; omega
  have h6 : (a < 60 || b < 60 || c < 60 || d < 60 || e < 60 || f + 1 < 60) = false := by simp; omega
  have h7 : (a < 0 || a > 100 || b < 0 || b > 100 || c < 0 || c > 100 || d < 0 || d > 100 || e < 0 || e > 100 || f < 0 || f > 100) = false := by simp; omega
  have h8 : (a < 60 || b < 60 || c < 60 || d < 60 || e < 60 || f < 60) = false := by simp; omega
  simp [h1, h2, h3, h4, h5, h6, h7, h8]
  have p1 : (d - 60) * (e + 1 - 60) - (d - 60) * (e - 60) = d - 60 := by
    rw [← Int.mul_sub]; omega
  have p2 : (e + 1 - 60) * (f + 1 - 60) - (e + 1 - 60) * (f - 60) = e + 1 - 60 := by
    rw [← Int.mul_sub]; omega
  have p3 : (e - 60) * (f + 1 - 60) - (e - 60) * (f - 60) = e - 60 := by
    rw [← Int.mul_sub]; omega
  have p4 : (f + 1 - 60) * (a - 60) - (f - 60) * (a - 60) = a - 60 := by
    rw [← Int.sub_mul]; omega
  omega

#print axioms d1_empty_quotient_zero_dist_right
#print axioms d1_empty_quotient_zero_dist_left
#print axioms d1_unverified_or_cycle_rejected
#print axioms d2_disguised_clone_rejected
#print axioms d2_truncated_prefix_positive_penalty
#print axioms d3_no_two_cycle_cache_pinning
#print axioms d3_microsecond_wiggle_rejected
#print axioms d4_negative_reserve_fails_closed
#print axioms d4_overflow_reserve_fails_closed
#print axioms d5_sarif_uri_rejects_all_escapes
#print axioms gate_ood_reject
#print axioms gate_floor_reject
#print axioms gate_pass_lower_bound
#print axioms gate_pass_upper_bound
#print axioms gate_separation_gap
#print axioms gate_strict_unit_step_a
#print axioms gate_hessian_ab
#print axioms gate_witness_lock80
#print axioms gate_witness_live_bench
#print axioms gate_witness_max
#print axioms e1_zero_or_nonpos_k_rejected
#print axioms e2_shift_similarity_not_psd
#print axioms e3_atomic_dryrun_eviction_preserves_store
#print axioms e4_goal_circular_quotient_zero
#print axioms e6_v21_6ring_lower_and_separation
#print axioms e6_v21_6ring_cyclic_hessian_ef

end ProofGateProofDistV20Hardened
