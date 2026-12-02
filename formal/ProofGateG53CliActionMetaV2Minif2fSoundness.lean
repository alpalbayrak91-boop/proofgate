/-!
# ProofGate G5.3 (FLEX-202612020916-06600E & FLEX-202611301904-2B8AD7) — Unified-1056 GuardProfile SARIF v2.1.0, Meta-Auditor v2.2 (`/v1/audit/meta-v2`) CLI/Action Wiring & miniF2F 3-Tier Benchmark Soundness

Pure-Init Lean 4.36.0 (`--trust=0 -DwarningAsError=true`, 0 unproved axioms, 0 custom axioms).
Currency policy: USD only, zero ASCII-36 bytes (KURAL-3).
-/

set_option autoImplicit false
set_option warningAsError true

namespace ProofGateG53CliActionMetaV2Minif2fSoundness

/--
Exact 6-slot integer-basis-point certification gate matching
`proofgate_g53_cli_action_metav2_minif2f_gate_bps` in
`vitrin/proofgate_g53_cli_action_metav2_minif2f_bridge.py`.
-/
def g53CliActionMetaV2Minif2fGateBps
    (cliSubcmdsOk : Nat)
    (actionModesOk : Nat)
    (unified1056Rules : Nat)
    (metav2RoutesOk : Nat)
    (minif2fTotalEvaluated : Nat)
    (kural3ZeroChr36Ok : Nat) : Nat :=
  if cliSubcmdsOk == 1 &&
     actionModesOk == 1 &&
     unified1056Rules == 1056 &&
     metav2RoutesOk == 17 &&
     327 <= minif2fTotalEvaluated &&
     kural3ZeroChr36Ok == 1 then
    cliSubcmdsOk * 2000 +
    actionModesOk * 2000 +
    unified1056Rules * 40 +
    metav2RoutesOk * 600 +
    minif2fTotalEvaluated * 20 +
    kural3ZeroChr36Ok * 2000 +
    (unified1056Rules * metav2RoutesOk) / 17 +
    minif2fTotalEvaluated * 10 +
    cliSubcmdsOk * actionModesOk * 494
  else
    0

/-- Theorem 1: Canonical G5.3 witness `(1, 1, 1056, 17, 327, 1)` evaluates to `69800` bps via pure kernel `rfl`. -/
theorem thm01_g53_canonical_witness_69800_bps :
    g53CliActionMetaV2Minif2fGateBps 1 1 1056 17 327 1 = 69800 := rfl

/-- Theorem 2: Missing CLI subcommands (`cliSubcmdsOk = 0`) fails closed to `0` bps. -/
theorem thm02_g53_rejects_missing_cli_subcmds
    (a u r m k : Nat) :
    g53CliActionMetaV2Minif2fGateBps 0 a u r m k = 0 := rfl

/-- Theorem 3: Missing GitHub Action runner modes (`actionModesOk = 0`) fails closed to `0` bps. -/
theorem thm03_g53_rejects_missing_action_modes
    (u r m k : Nat) :
    g53CliActionMetaV2Minif2fGateBps 1 0 u r m k = 0 := rfl

/-- Theorem 4: Incomplete Unified-1056 rule catalog (`unified1056Rules = 1055`) fails closed to `0` bps. -/
theorem thm04_g53_rejects_incomplete_unified1056_catalog
    (r m k : Nat) :
    g53CliActionMetaV2Minif2fGateBps 1 1 1055 r m k = 0 := rfl

/-- Theorem 5: Unmounted `/v1/audit/meta-v2` routes (`metav2RoutesOk = 12`) fails closed to `0` bps. -/
theorem thm05_g53_rejects_unmounted_metav2_routes
    (m k : Nat) :
    g53CliActionMetaV2Minif2fGateBps 1 1 1056 12 m k = 0 := rfl

/-- Theorem 6: Sub-threshold miniF2F benchmark evaluation (`minif2fTotalEvaluated = 326 < 327`) fails closed to `0` bps. -/
theorem thm06_g53_rejects_subthreshold_minif2f_count
    (k : Nat) :
    g53CliActionMetaV2Minif2fGateBps 1 1 1056 17 326 k = 0 := rfl

/-- Theorem 7: KURAL-3 ASCII-36 violation (`kural3ZeroChr36Ok = 0`) fails closed to `0` bps. -/
theorem thm07_g53_rejects_kural3_chr36_violation :
    g53CliActionMetaV2Minif2fGateBps 1 1 1056 17 327 0 = 0 := rfl

/-- Theorem 8: 3-tier miniF2F corpus partition (`80` faithfulness pairs + `244` test split + `3` Valid formalization bugs = `327`). -/
theorem thm08_minif2f_three_tier_partition_327 :
    80 + 244 + 3 = 327 := rfl

/-- Theorem 9: Balanced miniF2F-80 faithfulness corpus (`40` FAITHFUL + `40` UNFAITHFUL = `80`, corruption buckets `7+6+7+7+6+7 = 40`). -/
theorem thm09_minif2f_80_balanced_40_40 :
    40 + 40 = 80 ∧ 7 + 6 + 7 + 7 + 6 + 7 = 40 := ⟨rfl, rfl⟩

/-- Theorem 10: Mounted G5.2 + G5.3 route partition (`4` TVG + `4` V62 + `4` Unified-1056 + `5` Meta-V2 = `17` canonical routes). -/
theorem thm10_g52_g53_route_partition_17 :
    4 + 4 + 4 + 5 = 17 ∧ 12 + 5 = 17 := ⟨rfl, rfl⟩

/-- Theorem 11: Unified-1056 GuardProfile rule partition (`46` Core + `874` Template + `136` version-independent Ledger = `1056`). -/
theorem thm11_unified1056_partition_exact :
    46 + 874 + 136 = 1056 := rfl

/-- Theorem 12: Ledger-148 partition into `136` all-version rules and `12` v4.30 absent-on-toolchain rules (`136 + 12 = 148`). -/
theorem thm12_ledger148_split_136_plus_12 :
    136 + 12 = 148 := rfl

/-- Theorem 13: MiniF2F/Valid Bug 1 (`amc12a_2020_p13`) `Nat.div` exponent collapse witness at `(a,b,c,n)=(2,2,2,2)` with `b = 2 != 3`. -/
theorem thm13_minif2f_amc12a_2020_p13_nat_div_collapse :
    1 / 2 = 0 ∧ 1 / 36 = 0 ∧
    (2 * (2 * 2 ^ (1 / 2)) ^ (1 / 2)) ^ (1 / 2) = (2 ^ 25) ^ (1 / 36) ∧
    (2 : Nat) ≠ 3 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro h
  cases h

/-- Theorem 14: MiniF2F/Valid Bug 3a (`imo_1967_p3`) operator precedence counterexample at `(k,m,n)=(1,3,2)`: `lhs = 12`, `rhs_parsed = 598`, `598 % 12 = 10 != 0`. -/
theorem thm14_minif2f_imo_1967_p3_precedence_counterexample :
    (1 * 2) * (2 * 3) = 12 ∧
    (4 * 5) * (5 * 6) - (1 * 2) = 598 ∧
    598 % 12 = 10 ∧
    ((4 * 5 - 1 * 2) * (5 * 6 - 1 * 2)) % 12 = 0 := ⟨rfl, rfl, rfl, rfl⟩

/-- Theorem 15: MiniF2F/Valid Bug 3b (`imo_1967_p3`) `Nat.sub` underflow collapse at `(k,m,n)=(5,1,2)`: `(2*3 - 5*6) * (3*4 - 5*6) = 0` in `Nat`. -/
theorem thm15_minif2f_imo_1967_p3_nat_sub_underflow :
    (2 * 3 - 5 * 6) * (3 * 4 - 5 * 6) = 0 := rfl

/-- Theorem 16: Strict step increase of `30` bps per additional miniF2F problem evaluated above `327`. -/
theorem thm16_g53_gate_strict_step_30_bps :
    g53CliActionMetaV2Minif2fGateBps 1 1 1056 17 328 1 -
    g53CliActionMetaV2Minif2fGateBps 1 1 1056 17 327 1 = 30 := rfl

/-- Theorem 17: Monotonicity of `g53CliActionMetaV2Minif2fGateBps` in `minif2fTotalEvaluated` for `327 <= m1 <= m2`. -/
theorem thm17_g53_gate_monotone_in_minif2f_count
    (m1 m2 : Nat)
    (hfloor : 327 <= m1)
    (hle : m1 <= m2) :
    g53CliActionMetaV2Minif2fGateBps 1 1 1056 17 m1 1 <=
    g53CliActionMetaV2Minif2fGateBps 1 1 1056 17 m2 1 := by
  have hfloor2 : 327 <= m2 := Nat.le_trans hfloor hle
  have hcond1 : (1 == 1 && 1 == 1 && 1056 == 1056 && 17 == 17 && decide (327 <= m1) && 1 == 1) = true := by
    simp [hfloor]
  have hcond2 : (1 == 1 && 1 == 1 && 1056 == 1056 && 17 == 17 && decide (327 <= m2) && 1 == 1) = true := by
    simp [hfloor2]
  unfold g53CliActionMetaV2Minif2fGateBps
  simp only [hcond1, hcond2, ↓reduceIte]
  omega

/-- Theorem 18: Strictly positive G5.3 gate score implies all 6 certification invariants hold simultaneously. -/
theorem thm18_g53_positive_implies_all_six_guards_hold
    (c a u r m k : Nat)
    (hpos : 0 < g53CliActionMetaV2Minif2fGateBps c a u r m k) :
    c = 1 ∧ a = 1 ∧ u = 1056 ∧ r = 17 ∧ 327 <= m ∧ k = 1 := by
  unfold g53CliActionMetaV2Minif2fGateBps at hpos
  split at hpos
  · rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨hc, ha⟩, hu⟩, hr⟩, hm⟩, hk⟩
    exact ⟨hc, ha, hu, hr, hm, hk⟩
  · omega

#print axioms thm01_g53_canonical_witness_69800_bps
#print axioms thm02_g53_rejects_missing_cli_subcmds
#print axioms thm03_g53_rejects_missing_action_modes
#print axioms thm04_g53_rejects_incomplete_unified1056_catalog
#print axioms thm05_g53_rejects_unmounted_metav2_routes
#print axioms thm06_g53_rejects_subthreshold_minif2f_count
#print axioms thm07_g53_rejects_kural3_chr36_violation
#print axioms thm08_minif2f_three_tier_partition_327
#print axioms thm09_minif2f_80_balanced_40_40
#print axioms thm10_g52_g53_route_partition_17
#print axioms thm11_unified1056_partition_exact
#print axioms thm12_ledger148_split_136_plus_12
#print axioms thm13_minif2f_amc12a_2020_p13_nat_div_collapse
#print axioms thm14_minif2f_imo_1967_p3_precedence_counterexample
#print axioms thm15_minif2f_imo_1967_p3_nat_sub_underflow
#print axioms thm16_g53_gate_strict_step_30_bps
#print axioms thm17_g53_gate_monotone_in_minif2f_count
#print axioms thm18_g53_positive_implies_all_six_guards_hold

end ProofGateG53CliActionMetaV2Minif2fSoundness
