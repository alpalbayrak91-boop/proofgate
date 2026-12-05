-- SPDX-License-Identifier: MIT
-- Scope: Proves 22 algebraic/order/domain-separation invariants for ProofGate Core v1.7 Trilogy-2
-- (SARIF region monotonicity, 4-gate/6-tier lexicographic separation, Page-CUSUM latch,
-- and RFC 6962 iterative index decrease / domain separation).
-- Does NOT prove Python runtime equivalence or SHA-256 cryptographic collision resistance.
-- Note: rfc6962_domain_separation checks byte inequality (0x00 != 0x01) via decide;
-- all other 21 theorems are symbolic proofs over Nat/Int/Bool.
set_option autoImplicit false
set_option warningAsError true

namespace ProofGateCoreV17Trilogy2

-- 1. SARIF v2.1.0 Region Monotonicity (PG-EXP-D2)
def clampEndLine (startLine endLine : Nat) : Nat :=
  if endLine < startLine then startLine else endLine

def clampEndCol (startLine startCol endLine endCol : Nat) : Nat :=
  let el := clampEndLine startLine endLine
  if el == startLine then
    if endCol < startCol then startCol else endCol
  else
    if endCol < 1 then 1 else endCol

theorem sarif_end_line_ge_start (sl el : Nat) :
    sl <= clampEndLine sl el := by
  unfold clampEndLine
  split <;> omega

theorem sarif_same_line_end_col_ge_start (sl sc el ec : Nat)
    (h : clampEndLine sl el = sl) :
    sc <= clampEndCol sl sc el ec := by
  dsimp only [clampEndCol]
  simp [h]
  split <;> omega

theorem sarif_diff_line_end_col_pos (sl sc el ec : Nat)
    (h : clampEndLine sl el != sl) :
    1 <= clampEndCol sl sc el ec := by
  dsimp only [clampEndCol]
  have hne : (clampEndLine sl el == sl) = false := by
    simpa [bne] using h
  simp [hne]
  split <;> omega

-- 2. SARIF v2.1.0 Level Enum & URI Dotfile Injectivity (PG-EXP-D1/D3)
inductive SarifLevel where
  | error | warning | note | none
  deriving DecidableEq, Repr

def parseSarifLevel (s : String) : SarifLevel :=
  match s with
  | "error" => .error
  | "warning" => .warning
  | "note" => .note
  | "none" => .none
  | _ => .error

theorem sarif_level_unknown_failclosed (s : String)
    (h1 : s != "error") (h2 : s != "warning") (h3 : s != "note") (h4 : s != "none") :
    parseSarifLevel s = .error := by
  unfold parseSarifLevel
  split
  · rfl
  · simp at h2
  · simp at h3
  · simp at h4
  · rfl

def stripLeadingDotSlash : List Char -> List Char
  | '.' :: '/' :: rest => stripLeadingDotSlash rest
  | cs => cs

theorem strip_dot_slash_preserves_dotfile (c : Char) (rest : List Char)
    (hne : c != '/') :
    stripLeadingDotSlash ('.' :: c :: rest) = '.' :: c :: rest := by
  have hne' : c ≠ '/' := by simpa [bne] using hne
  unfold stripLeadingDotSlash
  split
  · next h =>
    injection h with _ h2
    injection h2 with hc _
    exact False.elim (hne' hc)
  · rfl

theorem dotfile_distinct_from_plain (rest : List Char) :
    stripLeadingDotSlash ('.' :: 'g' :: rest) ≠ stripLeadingDotSlash ('g' :: rest) := by
  simp [stripLeadingDotSlash]

-- 3. AgentEval Anti-Cancellation & Non-Compensatory Dominance (PG-EVAL-D1)
theorem p0_nat_no_cancellation (p0_fake p0_extra : Nat) :
    p0_fake + p0_extra = 0 ↔ (p0_fake = 0 ∧ p0_extra = 0) := by
  omega

def lex4GateBps (domainOk : Bool) (p0Total : Nat) (provOk : Bool)
    (refReachDiff : Bool) (refApproved : Bool) (qualityBps p1Penalty : Nat) : Int :=
  if !domainOk || qualityBps > 10000 then -26000
  else if p0Total > 0 then -25000
  else if !provOk then -24000
  else if !refReachDiff then -23000
  else if !refApproved then -22000
  else Int.ofNat (qualityBps - p1Penalty)

theorem lex4_malformed_strictly_below_p0 (p0 : Nat) (prov rr ra : Bool) (q p1 : Nat) :
    lex4GateBps false p0 prov rr ra q p1 = -26000 := by
  simp [lex4GateBps]

theorem lex4_p0_veto_dominates_quality (p0 : Nat) (hp0 : p0 > 0)
    (prov rr ra : Bool) (q p1 : Nat) (hq : q <= 10000) :
    lex4GateBps true p0 prov rr ra q p1 = -25000 := by
  unfold lex4GateBps
  have hq' : ¬(q > 10000) := by omega
  simp [hq', hp0]

theorem lex4_pass_strictly_above_any_veto (q p1 : Nat) (hq : q <= 10000) :
    -22000 < lex4GateBps true 0 true true true q p1 := by
  unfold lex4GateBps
  have hq' : ¬(q > 10000) := by omega
  simp [hq']
  omega

def lex6TierScore (ws cap prov live bud : Bool) (p1Total qualityBps : Nat) : Nat :=
  if !ws then 0
  else if !cap then 1
  else if !prov then 2
  else if !live then 3
  else
    let qc := if qualityBps > 10000 then 10000 else qualityBps
    if !bud || p1Total > 0 then 4 + qc else 10005 + qc

theorem lex6_fail_le_10004 (ws cap prov live bud : Bool) (p1 qBad : Nat)
    (hFail : !(ws && cap && prov && live && bud && (p1 == 0))) :
    lex6TierScore ws cap prov live bud p1 qBad <= 10004 := by
  dsimp only [lex6TierScore]
  cases ws <;> cases cap <;> cases prov <;> cases live <;> cases bud
  all_goals simp_all
  · by_cases hq : qBad > 10000 <;> simp [hq] <;> omega
  · have hp : 0 < p1 := by omega
    by_cases hq : qBad > 10000 <;> simp [hp, hq] <;> omega

theorem lex6_clean_ge_10005 (qClean : Nat) :
    10005 <= lex6TierScore true true true true true 0 qClean := by
  dsimp only [lex6TierScore]
  by_cases hq : qClean > 10000 <;> simp [hq] <;> omega

theorem lex6_strict_separation (ws cap prov live bud : Bool) (p1 qBad qClean : Nat)
    (hFail : !(ws && cap && prov && live && bud && (p1 == 0))) :
    lex6TierScore ws cap prov live bud p1 qBad <
      lex6TierScore true true true true true 0 qClean := by
  have h1 := lex6_fail_le_10004 ws cap prov live bud p1 qBad hFail
  have h2 := lex6_clean_ge_10005 qClean
  omega

-- 4. Page-CUSUM Monotone Latch & Drift Alarm (PG-EVAL-D2)
def cusumStep (s x k : Int) : Int :=
  if s + x - k < 0 then 0 else s + x - k

theorem cusum_step_nonneg (s x k : Int) : 0 <= cusumStep s x k := by
  unfold cusumStep
  split <;> omega

theorem cusum_step_monotone_state (s1 s2 x k : Int) (h : s1 <= s2) :
    cusumStep s1 x k <= cusumStep s2 x k := by
  unfold cusumStep
  split <;> split <;> omega

theorem cusum_step_monotone_obs (s x1 x2 k : Int) (h : x1 <= x2) :
    cusumStep s x1 k <= cusumStep s x2 k := by
  unfold cusumStep
  split <;> split <;> omega

def cusumLatch (prevQuarantined : Bool) (sNext threshold : Int) : Bool :=
  prevQuarantined || decide (sNext >= threshold)

theorem cusum_latch_absorbing (sNext threshold : Int) :
    cusumLatch true sNext threshold = true := by
  simp [cusumLatch]

-- 5. RFC 6962 Domain Separation & Iterative Halving Termination (PG-MRK-D1/D2)
theorem rfc6962_domain_separation (d l r : List UInt8) :
    (0x00 : UInt8) :: d ≠ (0x01 : UInt8) :: (l ++ r) := by
  intro h
  injection h with htag _
  exact absurd htag (by decide)

theorem iterative_sn_strict_decrease (sn : Nat) (hpos : 0 < sn) :
    sn / 2 < sn := by
  omega

theorem empty_prefix_nonzero_root_reject (oldSize newSize : Nat) (newIsEmptyRoot : Bool)
    (hOld : oldSize = 0) (hNew : 0 < newSize) (hEmpty : newIsEmptyRoot = true) :
    (if oldSize == 0 then
      if newSize == 0 then newIsEmptyRoot else !newIsEmptyRoot
     else true) = false := by
  have hNew0 : (newSize == 0) = false := by
    cases newSize with
    | zero => omega
    | succ _ => rfl
  simp [hOld, hNew0, hEmpty]

-- 6. Pure-AST 5-Slot Supermodular Certification Gate (v1.7 Trilogy-2)
private theorem mul_bound_40 (x y : Int) (hx : 0 <= x ∧ x <= 40) (hy : 0 <= y ∧ y <= 40) :
    0 <= x * y ∧ x * y <= 1600 := by
  constructor
  · exact Int.mul_nonneg hx.1 hy.1
  · have h1 : x * y <= 40 * y := Int.mul_le_mul_of_nonneg_right hx.2 hy.1
    have h2 : 40 * y <= 40 * 40 := Int.mul_le_mul_of_nonneg_left hy.2 (by omega)
    omega

def trilogy2SupermodGate (a b c d e : Int) : Int :=
  if a < 60 || b < 60 || c < 60 || d < 60 || e < 60 then -26000
  else if a > 100 || b > 100 || c > 100 || d > 100 || e > 100 then -29000
  else
    4700 + 140 * ((a - 60) + (b - 60) + (c - 60) + (d - 60) + (e - 60))
      + 2 * ((a - 60) * (b - 60) + (b - 60) * (c - 60) + (c - 60) * (d - 60) + (d - 60) * (e - 60) + (e - 60) * (a - 60))

theorem trilogy2_gate_separation_gap (a b c d e : Int)
    (ha : 60 <= a ∧ a <= 100) (hb : 60 <= b ∧ b <= 100)
    (hc : 60 <= c ∧ c <= 100) (hd : 60 <= d ∧ d <= 100)
    (he : 60 <= e ∧ e <= 100) :
    4700 <= trilogy2SupermodGate a b c d e ∧ trilogy2SupermodGate a b c d e <= 48700 := by
  unfold trilogy2SupermodGate
  have h1 : (a < 60 || b < 60 || c < 60 || d < 60 || e < 60) = false := by simp; omega
  have h2 : (a > 100 || b > 100 || c > 100 || d > 100 || e > 100) = false := by simp; omega
  rw [h1, h2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hab := mul_bound_40 (a - 60) (b - 60) (by omega) (by omega)
  have hbc := mul_bound_40 (b - 60) (c - 60) (by omega) (by omega)
  have hcd := mul_bound_40 (c - 60) (d - 60) (by omega) (by omega)
  have hde := mul_bound_40 (d - 60) (e - 60) (by omega) (by omega)
  have hea := mul_bound_40 (e - 60) (a - 60) (by omega) (by omega)
  omega

theorem trilogy2_gate_mixed_hessian_ab (a b c d e : Int)
    (ha : 60 <= a ∧ a <= 99) (hb : 60 <= b ∧ b <= 99)
    (hc : 60 <= c ∧ c <= 100) (hd : 60 <= d ∧ d <= 100)
    (he : 60 <= e ∧ e <= 100) :
    trilogy2SupermodGate (a + 1) (b + 1) c d e
      - trilogy2SupermodGate (a + 1) b c d e
      - trilogy2SupermodGate a (b + 1) c d e
      + trilogy2SupermodGate a b c d e = 2 := by
  unfold trilogy2SupermodGate
  have h1 : (a + 1 < 60 || b + 1 < 60 || c < 60 || d < 60 || e < 60) = false := by simp; omega
  have h2 : (a + 1 > 100 || b + 1 > 100 || c > 100 || d > 100 || e > 100) = false := by simp; omega
  have h3 : (a + 1 < 60 || b < 60 || c < 60 || d < 60 || e < 60) = false := by simp; omega
  have h4 : (a + 1 > 100 || b > 100 || c > 100 || d > 100 || e > 100) = false := by simp; omega
  have h5 : (a < 60 || b + 1 < 60 || c < 60 || d < 60 || e < 60) = false := by simp; omega
  have h6 : (a > 100 || b + 1 > 100 || c > 100 || d > 100 || e > 100) = false := by simp; omega
  have h7 : (a < 60 || b < 60 || c < 60 || d < 60 || e < 60) = false := by simp; omega
  have h8 : (a > 100 || b > 100 || c > 100 || d > 100 || e > 100) = false := by simp; omega
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, Bool.false_eq_true, ↓reduceIte]
  have hmul : (a + 1 - 60) * (b + 1 - 60) - (a + 1 - 60) * (b - 60) - (a - 60) * (b + 1 - 60) + (a - 60) * (b - 60) = 1 := by
    have e1 : (a + 1 - 60) * (b + 1 - 60) = (a - 60) * (b - 60) + (a - 60) + (b - 60) + 1 := by
      rw [show a + 1 - 60 = (a - 60) + 1 by omega, show b + 1 - 60 = (b - 60) + 1 by omega]
      simp [Int.add_mul, Int.mul_add]
      omega
    have e2 : (a + 1 - 60) * (b - 60) = (a - 60) * (b - 60) + (b - 60) := by
      rw [show a + 1 - 60 = (a - 60) + 1 by omega]
      simp [Int.add_mul]
    have e3 : (a - 60) * (b + 1 - 60) = (a - 60) * (b - 60) + (a - 60) := by
      rw [show b + 1 - 60 = (b - 60) + 1 by omega]
      simp [Int.mul_add]
    omega
  have hbc : (b + 1 - 60) * (c - 60) - (b - 60) * (c - 60) = c - 60 := by
    rw [show b + 1 - 60 = (b - 60) + 1 by omega]
    simp [Int.add_mul]
    omega
  have hea : (e - 60) * (a + 1 - 60) - (e - 60) * (a - 60) = e - 60 := by
    rw [show a + 1 - 60 = (a - 60) + 1 by omega]
    simp [Int.mul_add]
    omega
  omega

end ProofGateCoreV17Trilogy2

#print axioms ProofGateCoreV17Trilogy2.sarif_end_line_ge_start
#print axioms ProofGateCoreV17Trilogy2.sarif_same_line_end_col_ge_start
#print axioms ProofGateCoreV17Trilogy2.sarif_diff_line_end_col_pos
#print axioms ProofGateCoreV17Trilogy2.sarif_level_unknown_failclosed
#print axioms ProofGateCoreV17Trilogy2.strip_dot_slash_preserves_dotfile
#print axioms ProofGateCoreV17Trilogy2.dotfile_distinct_from_plain
#print axioms ProofGateCoreV17Trilogy2.p0_nat_no_cancellation
#print axioms ProofGateCoreV17Trilogy2.lex4_malformed_strictly_below_p0
#print axioms ProofGateCoreV17Trilogy2.lex4_p0_veto_dominates_quality
#print axioms ProofGateCoreV17Trilogy2.lex4_pass_strictly_above_any_veto
#print axioms ProofGateCoreV17Trilogy2.lex6_fail_le_10004
#print axioms ProofGateCoreV17Trilogy2.lex6_clean_ge_10005
#print axioms ProofGateCoreV17Trilogy2.lex6_strict_separation
#print axioms ProofGateCoreV17Trilogy2.cusum_step_nonneg
#print axioms ProofGateCoreV17Trilogy2.cusum_step_monotone_state
#print axioms ProofGateCoreV17Trilogy2.cusum_step_monotone_obs
#print axioms ProofGateCoreV17Trilogy2.cusum_latch_absorbing
#print axioms ProofGateCoreV17Trilogy2.rfc6962_domain_separation
#print axioms ProofGateCoreV17Trilogy2.iterative_sn_strict_decrease
#print axioms ProofGateCoreV17Trilogy2.empty_prefix_nonzero_root_reject
#print axioms ProofGateCoreV17Trilogy2.trilogy2_gate_separation_gap
#print axioms ProofGateCoreV17Trilogy2.trilogy2_gate_mixed_hessian_ab
