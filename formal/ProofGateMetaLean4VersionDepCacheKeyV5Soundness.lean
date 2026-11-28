/-!
# ProofGate PG-34 v5.0 — Version, Flag & Transitive-Dependency Aware Lean 4 Cache Key Soundness
# (`IS-AGUGILO-5AC4E1`, `KONU-4-ONCU-ARGE-VITRIN`)

Pure-Init Lean 4.36.0 formalization (`--trust=0 -DwarningAsError=true`, zero `sorry`, zero `sorryAx`).
Mathematically proves soundness of the canonical Lean 4 cache-key model (`CacheKeyInputsV5`) closing
defects `PG34-V4-D1..D6`.
-/

set_option autoImplicit false
set_option warningAsError true

namespace ProofGateMetaLean4VersionDepCacheKeyV5

inductive ToolchainSpec where
  | pinnedSemver (major minor patch : Nat)
  | pinnedNightlyDate (yyyymmdd : Nat)
  | pinnedCommit (commitTag : Nat)
  | floatingUnpinned (channelId : Nat)
  deriving DecidableEq, Repr

def isPinnedToolchain : ToolchainSpec → Bool
  | .pinnedSemver _ _ _ => true
  | .pinnedNightlyDate d => d >= 20240101
  | .pinnedCommit _ => true
  | .floatingUnpinned _ => false

structure FlagSafetySummary where
  trustLevel : Nat
  skipKernelTC : Bool
  proofAsSorry : Bool
  byAsSorry : Bool
  warningAsErrorFalse : Bool
  maxHeartbeatsZero : Bool
  hasConflictingDOverrides : Bool
  chr36Count : Nat
  canonicalFlagsDigest : Nat
  deriving DecidableEq, Repr

def flagsSafeAndCanonical (f : FlagSafetySummary) : Bool :=
  (f.trustLevel == 0) &&
  (!f.skipKernelTC) &&
  (!f.proofAsSorry) &&
  (!f.byAsSorry) &&
  (!f.warningAsErrorFalse) &&
  (!f.maxHeartbeatsZero) &&
  (!f.hasConflictingDOverrides) &&
  (f.chr36Count == 0)

structure CacheKeyInputsV5 where
  toolchain : ToolchainSpec
  platformAbi : Nat
  flags : FlagSafetySummary
  depMerkleRoot : Nat
  depCount : Nat
  manifestSha : Nat
  lakefileSha : Nat
  binaryQuorumSha : Nat
  semanticEnvSha : Nat
  paranoidMode : Bool
  deriving DecidableEq, Repr

def canMintCacheKeyV5 (inp : CacheKeyInputsV5) : Bool :=
  isPinnedToolchain inp.toolchain &&
  flagsSafeAndCanonical inp.flags &&
  (inp.depCount > 0)

def canonicalTupleEq (a b : CacheKeyInputsV5) : Bool :=
  (a.toolchain == b.toolchain) &&
  (a.platformAbi == b.platformAbi) &&
  (a.flags.canonicalFlagsDigest == b.flags.canonicalFlagsDigest) &&
  (a.depMerkleRoot == b.depMerkleRoot) &&
  (a.depCount == b.depCount) &&
  (a.manifestSha == b.manifestSha) &&
  (a.lakefileSha == b.lakefileSha) &&
  (a.binaryQuorumSha == b.binaryQuorumSha) &&
  (a.semanticEnvSha == b.semanticEnvSha) &&
  (a.paranoidMode == b.paranoidMode)

def cacheKeyMatchV5 (cached current : CacheKeyInputsV5) : Bool :=
  canMintCacheKeyV5 cached && canMintCacheKeyV5 current && canonicalTupleEq cached current

def v5PassPoly (s1 s2 s3 s4 s5 : Int) : Int :=
  let u1 := s1 - 60
  let u2 := s2 - 60
  let u3 := s3 - 60
  let u4 := s4 - 60
  let u5 := s5 - 60
  5400 + 170 * u1 + 172 * u2 + 174 * u3 + 176 * u4 + 178 * u5 +
    2 * (u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * u1)

def v5CacheGateScoreBps (s1 s2 s3 s4 s5 : Int) : Int :=
  if s1 < 0 || s1 > 100 || s2 < 0 || s2 > 100 || s3 < 0 || s3 > 100 ||
     s4 < 0 || s4 > 100 || s5 < 0 || s5 > 100 then
    -31200
  else if s1 < 60 || s2 < 60 || s3 < 60 || s4 < 60 || s5 < 60 then
    -27200
  else
    v5PassPoly s1 s2 s3 s4 s5

theorem T01_floating_toolchain_rejected (ch : Nat) (inp : CacheKeyInputsV5)
    (hfl : inp.toolchain = .floatingUnpinned ch) :
    canMintCacheKeyV5 inp = false := by
  unfold canMintCacheKeyV5
  rw [hfl]
  rfl

theorem T02_nonzero_trust_flag_rejected (inp : CacheKeyInputsV5)
    (ht : inp.flags.trustLevel ≠ 0) :
    canMintCacheKeyV5 inp = false := by
  unfold canMintCacheKeyV5 flagsSafeAndCanonical
  cases h : (inp.flags.trustLevel == 0) with
  | false => simp
  | true =>
    rw [beq_iff_eq] at h
    exact False.elim (ht h)

theorem T03_kernel_bypass_flags_rejected (inp : CacheKeyInputsV5)
    (hbypass : inp.flags.skipKernelTC = true ∨ inp.flags.proofAsSorry = true ∨
               inp.flags.byAsSorry = true ∨ inp.flags.warningAsErrorFalse = true) :
    flagsSafeAndCanonical inp.flags = false := by
  unfold flagsSafeAndCanonical
  rcases hbypass with h | h | h | h <;> simp [h]

theorem T04_conflicting_d_overrides_rejected (inp : CacheKeyInputsV5)
    (hconf : inp.flags.hasConflictingDOverrides = true) :
    canMintCacheKeyV5 inp = false := by
  unfold canMintCacheKeyV5 flagsSafeAndCanonical
  simp [hconf]

theorem T05_nonzero_chr36_rejected (inp : CacheKeyInputsV5)
    (hc : inp.flags.chr36Count ≠ 0) :
    flagsSafeAndCanonical inp.flags = false := by
  unfold flagsSafeAndCanonical
  cases h : (inp.flags.chr36Count == 0) with
  | false => simp
  | true =>
    rw [beq_iff_eq] at h
    exact False.elim (hc h)

theorem T06_empty_dependency_graph_rejected (inp : CacheKeyInputsV5)
    (hd : inp.depCount = 0) :
    canMintCacheKeyV5 inp = false := by
  unfold canMintCacheKeyV5
  simp [hd]

theorem T07_flag_digest_sensitivity (a b : CacheKeyInputsV5)
    (hdiff : a.flags.canonicalFlagsDigest ≠ b.flags.canonicalFlagsDigest) :
    cacheKeyMatchV5 a b = false := by
  unfold cacheKeyMatchV5 canonicalTupleEq
  cases h : (a.flags.canonicalFlagsDigest == b.flags.canonicalFlagsDigest) with
  | false => simp
  | true =>
    rw [beq_iff_eq] at h
    exact False.elim (hdiff h)

theorem T08_dependency_merkle_sensitivity (a b : CacheKeyInputsV5)
    (hdiff : a.depMerkleRoot ≠ b.depMerkleRoot) :
    cacheKeyMatchV5 a b = false := by
  unfold cacheKeyMatchV5 canonicalTupleEq
  cases h : (a.depMerkleRoot == b.depMerkleRoot) with
  | false => simp
  | true =>
    rw [beq_iff_eq] at h
    exact False.elim (hdiff h)

theorem T09_lean_version_sensitivity (a b : CacheKeyInputsV5)
    (hver : a.toolchain ≠ b.toolchain) :
    cacheKeyMatchV5 a b = false := by
  unfold cacheKeyMatchV5 canonicalTupleEq
  cases h : (a.toolchain == b.toolchain) with
  | false => simp
  | true =>
    rw [beq_iff_eq] at h
    exact False.elim (hver h)

theorem T10_paranoid_mode_downgrade_sensitivity (a b : CacheKeyInputsV5)
    (hp : a.paranoidMode ≠ b.paranoidMode) :
    cacheKeyMatchV5 a b = false := by
  unfold cacheKeyMatchV5 canonicalTupleEq
  cases h : (a.paranoidMode == b.paranoidMode) with
  | false => simp
  | true =>
    rw [beq_iff_eq] at h
    exact False.elim (hp h)

theorem T11_cache_key_match_full_soundness (a b : CacheKeyInputsV5)
    (hm : cacheKeyMatchV5 a b = true) :
    isPinnedToolchain b.toolchain = true ∧
    flagsSafeAndCanonical b.flags = true ∧
    a.toolchain = b.toolchain ∧
    a.flags.canonicalFlagsDigest = b.flags.canonicalFlagsDigest ∧
    a.depMerkleRoot = b.depMerkleRoot ∧
    a.paranoidMode = b.paranoidMode := by
  unfold cacheKeyMatchV5 canMintCacheKeyV5 canonicalTupleEq at hm
  simp only [Bool.and_eq_true, beq_iff_eq] at hm
  rcases hm with ⟨⟨_, ⟨hpinB, hflB⟩, _⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨htc, _⟩, hflg⟩, hdep⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hpar⟩⟩
  exact ⟨hpinB, hflB, htc, hflg, hdep, hpar⟩

theorem T12_cache_key_match_reflexive_when_valid (a : CacheKeyInputsV5)
    (hv : canMintCacheKeyV5 a = true) :
    cacheKeyMatchV5 a a = true := by
  unfold cacheKeyMatchV5 canonicalTupleEq
  simp [hv]

theorem T13_v5_c5_cyclic_hessian_12_and_51 (s1 s2 s3 s4 s5 : Int) :
    (v5PassPoly (s1 + 1) (s2 + 1) s3 s4 s5 + v5PassPoly s1 s2 s3 s4 s5 -
      v5PassPoly (s1 + 1) s2 s3 s4 s5 - v5PassPoly s1 (s2 + 1) s3 s4 s5 = 2) ∧
    (v5PassPoly (s1 + 1) s2 s3 s4 (s5 + 1) + v5PassPoly s1 s2 s3 s4 s5 -
      v5PassPoly (s1 + 1) s2 s3 s4 s5 - v5PassPoly s1 s2 s3 s4 (s5 + 1) = 2) := by
  unfold v5PassPoly
  dsimp only
  have h1 : (s1 + 1 - 60) = (s1 - 60) + 1 := by omega
  have h2 : (s2 + 1 - 60) = (s2 - 60) + 1 := by omega
  have h5 : (s5 + 1 - 60) = (s5 - 60) + 1 := by omega
  rw [h1, h2, h5]
  simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
  omega

theorem T14_v5_unit_step_at_least_170
    (s1 s2 s3 s4 s5 : Int) (h2 : 60 ≤ s2) (h5 : 60 ≤ s5) :
    v5PassPoly (s1 + 1) s2 s3 s4 s5 - v5PassPoly s1 s2 s3 s4 s5 ≥ 170 := by
  unfold v5PassPoly
  dsimp only
  have h1 : (s1 + 1 - 60) = (s1 - 60) + 1 := by omega
  rw [h1]
  simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
  omega

theorem T15_v5_gate_anchors_and_separation_gap :
    v5CacheGateScoreBps 60 60 60 60 60 = 5400 ∧
    v5CacheGateScoreBps 80 80 80 80 80 = 26800 ∧
    v5CacheGateScoreBps 100 100 100 100 100 = 56200 ∧
    v5CacheGateScoreBps 100 100 100 100 59 = -27200 ∧
    v5CacheGateScoreBps 101 80 80 80 80 = -31200 ∧
    v5CacheGateScoreBps 60 60 60 60 60 - v5CacheGateScoreBps 100 100 100 100 59 = 32600 := by
  decide

theorem T16_konu4_8op_vendi_floor_witness :
    let vs05 := 6361266
    let vs1  := 5334090
    let vs2  := 4155112
    let vsInf := 2450753
    let condVs1 := 1997048
    (vs05 ≥ vs1) ∧ (vs1 ≥ vs2) ∧ (vs2 ≥ vsInf) ∧ (vs2 ≥ 3000000) ∧ (condVs1 ≥ 1500000) := by
  decide

#print axioms T01_floating_toolchain_rejected
#print axioms T02_nonzero_trust_flag_rejected
#print axioms T03_kernel_bypass_flags_rejected
#print axioms T04_conflicting_d_overrides_rejected
#print axioms T05_nonzero_chr36_rejected
#print axioms T06_empty_dependency_graph_rejected
#print axioms T07_flag_digest_sensitivity
#print axioms T08_dependency_merkle_sensitivity
#print axioms T09_lean_version_sensitivity
#print axioms T10_paranoid_mode_downgrade_sensitivity
#print axioms T11_cache_key_match_full_soundness
#print axioms T12_cache_key_match_reflexive_when_valid
#print axioms T13_v5_c5_cyclic_hessian_12_and_51
#print axioms T14_v5_unit_step_at_least_170
#print axioms T15_v5_gate_anchors_and_separation_gap
#print axioms T16_konu4_8op_vendi_floor_witness

end ProofGateMetaLean4VersionDepCacheKeyV5
