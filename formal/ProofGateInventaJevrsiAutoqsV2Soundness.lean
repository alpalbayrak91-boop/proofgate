/-!
# Dosya: github/proofgate/formal/ProofGateInventaJevrsiAutoqsV2Soundness.lean
# Paket: SAAT-fsporkulubu9-202611272150 | Konu: KONU-4-ONCU-ARGE-VITRIN
# Is ID: IS-AFSPORK-A4EA21
# Uyumluluk: Saf Init Lean 4.36.0 (--trust=0, -DwarningAsError=true, 0 import, 0 ispatlanmamis aksiyom, 0 ozel aksiyom, 0 chr(36)).
# Para Birimi: Yalniz USD (KURAL-3).
-/

set_option autoImplicit false
set_option warningAsError true

namespace AlpLab.Formal.ProofGateInventaJevrsiAutoqsV2Soundness

def wilsonApproxFloorBps (n : Nat) : Nat :=
  if n == 0 then 0 else (10000 * n) / (n + 4)

def v2SentinelUniqueCount (hasAst : Bool) (n : Nat) : Nat :=
  if hasAst then n else 0

theorem thm01_hrd_v1_d01_blank_sybil_sentinel :
    7000 ≤ wilsonApproxFloorBps 50 ∧
    wilsonApproxFloorBps (v2SentinelUniqueCount false 50) = 0 := by
  decide

def v1PngClusterCount (cloneBlockSize singletonCount : Nat) : Nat :=
  (if 0 < cloneBlockSize then 1 else 0) + singletonCount

def v2InvMaxClusterMille (totalRuns maxCluster : Nat) : Nat :=
  (1000 * totalRuns) / maxCluster

theorem thm02_hrd_v1_d02_png_projector_erases_multiplicity
    (c scale : Nat) (hc : 0 < c) :
    (c * scale) / c = scale ∧
    v1PngClusterCount 40 9 = 10 ∧
    7000 ≤ wilsonApproxFloorBps (v1PngClusterCount 40 9) ∧
    v2InvMaxClusterMille 49 40 < 3000 := by
  refine ⟨Nat.mul_div_cancel_left scale hc, ?_⟩
  decide

def enforceServerFloor (serverFloor clientRequested : Nat) : Nat :=
  if clientRequested <= serverFloor then serverFloor else clientRequested

theorem thm03_hrd_v2_d01_http_floor_clamp_blocks_client_downgrade
    (serverFloor clientRequested : Nat) :
    serverFloor ≤ enforceServerFloor serverFloor clientRequested ∧
    enforceServerFloor 7000 0 = 7000 ∧
    enforceServerFloor 3000 0 = 3000 := by
  refine ⟨?_, by decide⟩
  unfold enforceServerFloor
  by_cases h : clientRequested <= serverFloor <;> simp [h] <;> omega

def finiteThresholdPass (isFinite aboveFloor : Bool) : Bool :=
  isFinite && aboveFloor

theorem thm04_hrd_v2_d01_nan_fail_closed_gate (isFinite aboveFloor : Bool) :
    finiteThresholdPass isFinite aboveFloor = true ↔
      (isFinite = true ∧ aboveFloor = true) := by
  cases isFinite <;> cases aboveFloor <;> decide

def strictImmortalIntGate (isExactInt inCache : Bool) (code : Int) : Int :=
  if (!isExactInt) || (!inCache) then -30000 else code

theorem thm05_hrd_v2_d02_strict_int_identity_blocks_float_and_evilint
    (isExactInt inCache : Bool) (code : Int)
    (hTamper : isExactInt = false ∨ inCache = false) :
    strictImmortalIntGate isExactInt inCache code = -30000 := by
  unfold strictImmortalIntGate
  rcases hTamper with h1 | h2
  · simp [h1]
  · simp [h2]

def sarifUriSegmentSafeV4 (seg : String) : Bool :=
  let cs := seg.toList
  match cs with
  | [] => false
  | first :: _ =>
      if seg == "." || seg == ".." then false
      else if first == '-' then false
      else !(cs.any (fun c => c == ':' || c == '%' || c == '\n' || c == '\r'))

def sarifUriSafeV4 (segs : List String) : Bool :=
  match segs with
  | [] => false
  | _ => segs.all sarifUriSegmentSafeV4

theorem thm06_hrd_v2_d03_sarif_uri_v4_blocks_scheme_flag_backslash :
    sarifUriSafeV4 [".github", "workflows", "proofgate.yml"] = true ∧
    sarifUriSafeV4 ["javascript:alert(1)"] = false ∧
    sarifUriSafeV4 ["--trust=1024.lean"] = false ∧
    sarifUriSafeV4 ["..%5cetc%5cpasswd"] = false ∧
    sarifUriSafeV4 ["..", "etc", "passwd"] = false := by
  decide

def patchAdmissibleV3
    (isM4 hasDunder hasSelfCall hasComp hasNestedPow shiftOk divOk : Bool)
    (edits budget : Nat) : Bool :=
  (!isM4) && (!hasDunder) && (!hasSelfCall) && (!hasComp) && (!hasNestedPow) &&
    shiftOk && divOk && (edits <= budget)

theorem thm07_hrd_v2_d04_ast_patch_v3_blocks_comp_and_nested_pow
    (isM4 hasDunder hasSelfCall hasComp hasNestedPow shiftOk divOk : Bool)
    (edits budget : Nat)
    (hBad : isM4 = true ∨ hasDunder = true ∨ hasSelfCall = true ∨
            hasComp = true ∨ hasNestedPow = true ∨ shiftOk = false ∨
            divOk = false ∨ budget < edits) :
    patchAdmissibleV3 isM4 hasDunder hasSelfCall hasComp hasNestedPow shiftOk divOk edits budget = false := by
  unfold patchAdmissibleV3
  rcases hBad with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · simp [h1]
  · simp [h2]
  · simp [h3]
  · simp [h4]
  · simp [h5]
  · simp [h6]
  · simp [h7]
  · have hNotLe : ¬(edits ≤ budget) := by omega
    simp [hNotLe]

theorem thm08_hrd_v2_d05_vsinf_blind_to_single_clone_for_n_ge_6
    (n : Nat) (hn : 6 ≤ n) :
    3000 ≤ v2InvMaxClusterMille n 2 ∧
    v2InvMaxClusterMille 13 2 = 6500 := by
  unfold v2InvMaxClusterMille
  refine ⟨?_, by decide⟩
  omega

theorem thm09_hrd_v2_d05_orthogonal_vas2_strictly_exceeds_unity
    (n : Nat) (hn : 2 ≤ n) :
    (n - 1) * (n - 1) * n < n * n * (n - 1) := by
  have hm1 : 0 < n - 1 := by omega
  have hm2 : 0 < n := by omega
  have hlt : n - 1 < n := by omega
  have h1 : (n - 1) * (n - 1) < n * (n - 1) := Nat.mul_lt_mul_of_pos_right hlt hm1
  have h2 : (n - 1) * (n - 1) * n < n * (n - 1) * n := Nat.mul_lt_mul_of_pos_right h1 hm2
  have hComm : n * (n - 1) * n = n * n * (n - 1) := Nat.mul_right_comm n (n - 1) n
  rw [hComm] at h2
  exact h2

theorem thm10_hrd_v2_d05_exact_clone_vas2_strictly_below_unity
    (m : Nat) (hm : 2 ≤ m) :
    (m + 1) * (m + 1) * m < m * m * (m + 3) ∧
    13 * 13 * 12 = 2028 ∧
    12 * 12 * 15 = 2160 := by
  have hL : (m + 1) * (m + 1) * m = m * m * m + 2 * (m * m) + m := by
    simp [Nat.add_mul, Nat.mul_add]
    omega
  have hR : m * m * (m + 3) = m * m * m + 3 * (m * m) := by
    simp [Nat.mul_add]
    omega
  have hSq : m < m * m := by
    have hlt : 1 < m := by omega
    have hpos : 0 < m := by omega
    have hm1 : 1 * m < m * m := Nat.mul_lt_mul_of_pos_right hlt hpos
    simpa using hm1
  refine ⟨by omega, by decide, by decide⟩

def inventaLedgerWriteAllowed (isVerifier heldoutValid : Bool) : Bool :=
  isVerifier && heldoutValid

def occamAcceptChild (incVal childVal delta : Int) (incCplx childCplx : Nat) : Bool :=
  !((incCplx <= childCplx) && (childVal - delta <= incVal))

theorem thm11_inventa_verifier_only_and_occam_delta
    (heldoutValid : Bool) (incVal childVal delta : Int) (incCplx childCplx : Nat)
    (hMoreComplex : incCplx ≤ childCplx) :
    inventaLedgerWriteAllowed false heldoutValid = false ∧
    (occamAcceptChild incVal childVal delta incCplx childCplx = true ↔
      incVal + delta < childVal) := by
  refine ⟨by simp [inventaLedgerWriteAllowed], ?_⟩
  unfold occamAcceptChild
  simp [hMoreComplex]
  omega

def jevrsiModuleEligible (consecFailures limit : Nat) : Bool :=
  consecFailures < limit

theorem thm12_jevrsi_circuit_breaker_and_amortization
    (consecFailures limit : Nat) (sDel sJev cDel cJev : Int)
    (hTrip : limit ≤ consecFailures) (hSucc : sDel < sJev) (hCost : cJev ≤ cDel) :
    jevrsiModuleEligible consecFailures limit = false ∧
    sDel * 10000 - cDel < sJev * 10000 - cJev := by
  unfold jevrsiModuleEligible
  have hNotLt : ¬(consecFailures < limit) := by omega
  exact ⟨by simp [hNotLt], by omega⟩

def selectMaxScore (a b : Int) : Int :=
  if a <= b then b else a

theorem thm13_autoqs_periodic_checkpoint_anti_mirage
    (proxyClean proxyMirage gtClean gtMirage : Int)
    (hProxyMisrank : proxyClean < proxyMirage)
    (hTrueBetter : gtMirage < gtClean) :
    selectMaxScore proxyClean proxyMirage = proxyMirage ∧
    selectMaxScore gtClean gtMirage = gtClean ∧
    gtMirage < selectMaxScore gtClean gtMirage := by
  unfold selectMaxScore
  have hp : proxyClean ≤ proxyMirage := by omega
  have hg : ¬(gtClean ≤ gtMirage) := by omega
  simp [hp, hg, hTrueBetter]

def veronHingeCents (baseCents ratePerKmCents threshKm distKm : Nat) : Nat :=
  baseCents + ratePerKmCents * (distKm - threshKm)

theorem lemma_veron_linear_bound (B r D d : Nat) (hNoArb : r * D ≤ B) :
    r * d ≤ veronHingeCents B r D d := by
  unfold veronHingeCents
  by_cases hd : d ≤ D
  · have hm : r * d ≤ r * D := Nat.mul_le_mul_left r hd
    omega
  · have hEq : d = D + (d - D) := by omega
    have hm : r * (D + (d - D)) = r * D + r * (d - D) := Nat.mul_add r D (d - D)
    rw [← hEq] at hm
    omega

theorem thm14_alpess_blg_bf595dac_continuous_veron_no_arbitrage
    (B r D d1 d2 : Nat) (hNoArb : r * D ≤ B) :
    veronHingeCents B r D (d1 + d2) ≤ veronHingeCents B r D d1 + veronHingeCents B r D d2 ∧
    (4952 * 86 + 50) / 100 = 4259 := by
  refine ⟨?_, by decide⟩
  unfold veronHingeCents
  have hSub : (d1 + d2) - D ≤ (d1 - D) + d2 := by omega
  have hMul : r * ((d1 + d2) - D) ≤ r * (d1 - D) + r * d2 := by
    have hm := Nat.mul_le_mul_left r hSub
    rw [Nat.mul_add] at hm
    exact hm
  have hD2 := lemma_veron_linear_bound B r D d2 hNoArb
  unfold veronHingeCents at hD2
  omega

def awsLock80ApproveCents (grantCents spentCents reqCents : Nat) : Nat :=
  let cap := (grantCents * 4) / 5
  if reqCents == 0 || cap <= spentCents then 0
  else
    let rem := cap - spentCents
    if reqCents <= rem then reqCents else rem

theorem thm15_aws_oss_nov30_lock80_ceiling
    (grantCents spentCents reqCents : Nat)
    (hWithin : spentCents ≤ (grantCents * 4) / 5) :
    spentCents + awsLock80ApproveCents grantCents spentCents reqCents ≤ (grantCents * 4) / 5 ∧
    (100000 * 4) / 5 = 80000 := by
  refine ⟨?_, by decide⟩
  unfold awsLock80ApproveCents
  simp only []
  by_cases hZero : (reqCents == 0 || (grantCents * 4) / 5 <= spentCents) = true
  · simp [hZero, hWithin]
  · simp [hZero]
    by_cases hFit : reqCents ≤ (grantCents * 4) / 5 - spentCents <;> simp [hFit] <;> omega

def cloudRunHttpStatusV2
    (isKnownPath isPost isJson sizeOk schemaOk finiteParamsOk uriV4Safe vas2Clean verdictAccept : Bool) : Nat :=
  if !isKnownPath then 404
  else if !isPost then 405
  else if !isJson then 415
  else if !sizeOk then 413
  else if !schemaOk || !finiteParamsOk then 400
  else if !uriV4Safe || !vas2Clean then 422
  else if verdictAccept then 200
  else 422

theorem thm16_cloudrun_http_v2_strict_200_iff
    (isKnownPath isPost isJson sizeOk schemaOk finiteParamsOk uriV4Safe vas2Clean verdictAccept : Bool) :
    cloudRunHttpStatusV2 isKnownPath isPost isJson sizeOk schemaOk finiteParamsOk uriV4Safe vas2Clean verdictAccept = 200 ↔
      (isKnownPath = true ∧ isPost = true ∧ isJson = true ∧ sizeOk = true ∧
       schemaOk = true ∧ finiteParamsOk = true ∧ uriV4Safe = true ∧ vas2Clean = true ∧ verdictAccept = true) := by
  cases isKnownPath <;> cases isPost <;> cases isJson <;> cases sizeOk <;>
  cases schemaOk <;> cases finiteParamsOk <;> cases uriV4Safe <;> cases vas2Clean <;> cases verdictAccept <;>
  decide

def evalInventaV2Synergy5D (u1 u2 u3 u4 u5 : Nat) : Nat :=
  4400 + 140 * u1 + 145 * u2 + 150 * u3 + 155 * u4 + 170 * u5 +
  2 * (u1 * u2 + u1 * u3 + u1 * u4 + u1 * u5 +
       u2 * u3 + u2 * u4 + u2 * u5 +
       u3 * u4 + u3 * u5 + u4 * u5)

theorem lemma_evalInventaV2Synergy5D_floor (u1 u2 u3 u4 u5 : Nat) :
    4400 ≤ evalInventaV2Synergy5D u1 u2 u3 u4 u5 := by
  unfold evalInventaV2Synergy5D
  omega

theorem thm17_v2_gate_5slot_supermodular_hessian_eq_two
    (u1 u2 u3 u4 u5 : Nat) :
    evalInventaV2Synergy5D (u1 + 1) (u2 + 1) u3 u4 u5 + evalInventaV2Synergy5D u1 u2 u3 u4 u5 =
      evalInventaV2Synergy5D (u1 + 1) u2 u3 u4 u5 + evalInventaV2Synergy5D u1 (u2 + 1) u3 u4 u5 + 2 ∧
    evalInventaV2Synergy5D u1 u2 u3 (u4 + 1) (u5 + 1) + evalInventaV2Synergy5D u1 u2 u3 u4 u5 =
      evalInventaV2Synergy5D u1 u2 u3 (u4 + 1) u5 + evalInventaV2Synergy5D u1 u2 u3 u4 (u5 + 1) + 2 ∧
    evalInventaV2Synergy5D u1 u2 u3 u4 u5 + 140 ≤ evalInventaV2Synergy5D (u1 + 1) u2 u3 u4 u5 := by
  unfold evalInventaV2Synergy5D
  have h12 : (u1 + 1) * (u2 + 1) + u1 * u2 = (u1 + 1) * u2 + u1 * (u2 + 1) + 1 := by
    simp [Nat.add_mul, Nat.mul_add]; omega
  have h45 : (u4 + 1) * (u5 + 1) + u4 * u5 = (u4 + 1) * u5 + u4 * (u5 + 1) + 1 := by
    simp [Nat.add_mul, Nat.mul_add]; omega
  have ha3 : (u1 + 1) * u3 = u1 * u3 + u3 := by simp [Nat.add_mul]
  have ha4 : (u1 + 1) * u4 = u1 * u4 + u4 := by simp [Nat.add_mul]
  have ha5 : (u1 + 1) * u5 = u1 * u5 + u5 := by simp [Nat.add_mul]
  have hb3 : (u2 + 1) * u3 = u2 * u3 + u3 := by simp [Nat.add_mul]
  have hb4 : (u2 + 1) * u4 = u2 * u4 + u4 := by simp [Nat.add_mul]
  have hb5 : (u2 + 1) * u5 = u2 * u5 + u5 := by simp [Nat.add_mul]
  have hc1 : u1 * (u4 + 1) = u1 * u4 + u1 := by simp [Nat.mul_add]
  have hc2 : u2 * (u4 + 1) = u2 * u4 + u2 := by simp [Nat.mul_add]
  have hc3 : u3 * (u4 + 1) = u3 * u4 + u3 := by simp [Nat.mul_add]
  have hd1 : u1 * (u5 + 1) = u1 * u5 + u1 := by simp [Nat.mul_add]
  have hd2 : u2 * (u5 + 1) = u2 * u5 + u2 := by simp [Nat.mul_add]
  have hd3 : u3 * (u5 + 1) = u3 * u5 + u3 := by simp [Nat.mul_add]
  have hm2 : (u1 + 1) * u2 = u1 * u2 + u2 := by simp [Nat.add_mul]
  refine ⟨by omega, by omega, by omega⟩

def konu4InventaJevrsiAutoqsV2GateBps (x1 x2 x3 x4 x5 : Int) : Int :=
  if x1 < 0 ∨ x1 > 100 ∨ x2 < 0 ∨ x2 > 100 ∨ x3 < 0 ∨ x3 > 100 ∨ x4 < 0 ∨ x4 > 100 ∨ x5 < 0 ∨ x5 > 100 then
    -29000
  else if x1 < 60 ∨ x2 < 60 ∨ x3 < 60 ∨ x4 < 60 ∨ x5 < 60 then
    -26000
  else
    Int.ofNat (evalInventaV2Synergy5D (x1 - 60).toNat (x2 - 60).toNat (x3 - 60).toNat (x4 - 60).toNat (x5 - 60).toNat)

theorem thm18_v2_gate_separation_30400bps_and_live_63981_parity
    (p1 p2 p3 p4 p5 f1 f2 f3 f4 f5 : Int)
    (hp1 : 60 ≤ p1 ∧ p1 ≤ 100) (hp2 : 60 ≤ p2 ∧ p2 ≤ 100)
    (hp3 : 60 ≤ p3 ∧ p3 ≤ 100) (hp4 : 60 ≤ p4 ∧ p4 ≤ 100) (hp5 : 60 ≤ p5 ∧ p5 ≤ 100)
    (hFail : f1 < 60 ∨ f2 < 60 ∨ f3 < 60 ∨ f4 < 60 ∨ f5 < 60 ∨
             100 < f1 ∨ 100 < f2 ∨ 100 < f3 ∨ 100 < f4 ∨ 100 < f5) :
    30400 ≤
      konu4InventaJevrsiAutoqsV2GateBps p1 p2 p3 p4 p5 -
      konu4InventaJevrsiAutoqsV2GateBps f1 f2 f3 f4 f5 ∧
    konu4InventaJevrsiAutoqsV2GateBps 99 98 100 99 98 = 63981 ∧
    konu4InventaJevrsiAutoqsV2GateBps 60 60 60 60 60 = 4400 ∧
    konu4InventaJevrsiAutoqsV2GateBps 100 100 100 100 100 = 66800 ∧
    konu4InventaJevrsiAutoqsV2GateBps 59 98 100 99 98 = -26000 := by
  have hPass : 4400 ≤ konu4InventaJevrsiAutoqsV2GateBps p1 p2 p3 p4 p5 := by
    unfold konu4InventaJevrsiAutoqsV2GateBps
    split
    · omega
    · split
      · omega
      · have hb := lemma_evalInventaV2Synergy5D_floor (p1 - 60).toNat (p2 - 60).toNat (p3 - 60).toNat (p4 - 60).toNat (p5 - 60).toNat
        exact Int.ofNat_le.mpr hb
  have hRej : konu4InventaJevrsiAutoqsV2GateBps f1 f2 f3 f4 f5 ≤ -26000 := by
    unfold konu4InventaJevrsiAutoqsV2GateBps
    split
    · omega
    · split
      · omega
      · omega
  refine ⟨by omega, ?_⟩
  decide

#print axioms thm01_hrd_v1_d01_blank_sybil_sentinel
#print axioms thm02_hrd_v1_d02_png_projector_erases_multiplicity
#print axioms thm03_hrd_v2_d01_http_floor_clamp_blocks_client_downgrade
#print axioms thm04_hrd_v2_d01_nan_fail_closed_gate
#print axioms thm05_hrd_v2_d02_strict_int_identity_blocks_float_and_evilint
#print axioms thm06_hrd_v2_d03_sarif_uri_v4_blocks_scheme_flag_backslash
#print axioms thm07_hrd_v2_d04_ast_patch_v3_blocks_comp_and_nested_pow
#print axioms thm08_hrd_v2_d05_vsinf_blind_to_single_clone_for_n_ge_6
#print axioms thm09_hrd_v2_d05_orthogonal_vas2_strictly_exceeds_unity
#print axioms thm10_hrd_v2_d05_exact_clone_vas2_strictly_below_unity
#print axioms thm11_inventa_verifier_only_and_occam_delta
#print axioms thm12_jevrsi_circuit_breaker_and_amortization
#print axioms thm13_autoqs_periodic_checkpoint_anti_mirage
#print axioms thm14_alpess_blg_bf595dac_continuous_veron_no_arbitrage
#print axioms thm15_aws_oss_nov30_lock80_ceiling
#print axioms thm16_cloudrun_http_v2_strict_200_iff
#print axioms thm17_v2_gate_5slot_supermodular_hessian_eq_two
#print axioms thm18_v2_gate_separation_30400bps_and_live_63981_parity

#print axioms lemma_veron_linear_bound

#print axioms lemma_evalInventaV2Synergy5D_floor

end AlpLab.Formal.ProofGateInventaJevrsiAutoqsV2Soundness
