-- SPDX-FileCopyrightText: 2026 AlpLab Research
-- SPDX-License-Identifier: MIT

/-
================================================================================
ProofGate P0 Hardening — Strict CPU Worker Cap & Bound Merkle Signer/Timestamp
(GPT-FILO-20261204-360C14 P0 #1 & P0 #2)
================================================================================

NEYI KANITLAR (WHAT THIS FILE PROVES):
1. Kesin CPU Worker Siniri (`resolveLeanMaxWorkers`, evrensel Nat uzerinde):
   - `resolveLeanMaxWorkers_le_cpuCap`: Her `fileCount`, `cpuCount`, `req` icin
     sonuc daima `cpuCap cpuCount` degerini asmaz (override verilse bile).
   - `resolveLeanMaxWorkers_le_globalCap`: Sonuc daima `<= 4`.
   - `resolveLeanMaxWorkers_ge_one`: Sonuc daima `>= 1`.
   - `resolveLeanMaxWorkers_le_fileCount`: `fileCount >= 1` iken sonuc `<= fileCount`.
   - `resolveLeanMaxWorkers_2vcpu_override_bounded`: 2-vCPU (`cpuCount = 2`) uzerinde
     herhangi bir `req` (3, 4, 64, ...) ile sonuc daima `<= 2`.

2. Merkle Tasdik Makbuzu Guvenilir Imzaci & Bagli Zaman Damgasi (evrensel):
   - `merkle_verify_rejects_legacy_v1`: `isV11BoundPayload = false` olan tum eski/eksik
     makbuzlar fail-closed reddedilir (`!= .accept`).
   - `merkle_verify_rejects_untrusted_signer`: `allowUntrusted = false` ve
     `signerTrusted = false` iken tum makbuzlar fail-closed reddedilir.
   - `merkle_verify_rejects_tampered_timestamp`: `signedAtBoundAndValid = false` iken
     tum makbuzlar reddedilir.
   - `merkle_verify_rejects_expired_or_future`: `timestampWithinWindow = false` iken
     tum makbuzlar reddedilir.
   - `merkle_verify_accept_implies_all_invariants`: `.accept` donmesi tum guvenlik
     kosullarinin (v1.1.0 bagli yuk, gecerli bagli zaman damgasi, gecerli Ed25519
     imzasi, gecerli Merkle koku, zaman penceresi ve guvenilir imzaci veya acik
     opt-in) ayni anda saglanmasini zorunlu kilar.

NEYI KANITLAMAZ (WHAT THIS FILE DOES NOT PROVE):
1. Node.js WebCrypto `subtle.verify` Ed25519 kriptografik temelinin veya SHA-256
   carpisma direncinin kriptografik guvenligini kanitlamaz.
2. Python `os.cpu_count()` sistem cagrisinin cgroup/container kotalarini dogru
   okudugunu kanitlamaz; verilen `cpuCount` uzerinden sinir degismezini kanitlar.
3. JavaScript/Python soyut model ile gercek runtime kaynak kodu arasindaki
   derleyici/yorumlayici esdegerligini kanitlamaz (bu katman birim + Node.js
   entegrasyon testleriyle dogrulanir).

Derleme profili: Pure-Init Lean 4.36.0, sifir Mathlib, --trust=0,
-DwarningAsError=true, sifir sorry, sifir ozel axiom, sifir native_decide.
-/

namespace ProofGateP0WorkerCapAndMerkleSignerSoundness

/-! ## 1. Strict CPU Worker Ceiling Model -/

def globalWorkerCap : Nat := 4

def effectiveCpus (cpuCount : Nat) : Nat :=
  if cpuCount = 0 then 2 else cpuCount

def cpuCap (cpuCount : Nat) : Nat :=
  Nat.max 1 (Nat.min globalWorkerCap (effectiveCpus cpuCount))

def workerCap (cpuCount : Nat) (req : Option Nat) : Nat :=
  let cCap := cpuCap cpuCount
  match req with
  | some r => if r >= 1 then Nat.max 1 (Nat.min cCap r) else cCap
  | none => cCap

def resolveLeanMaxWorkers (fileCount cpuCount : Nat) (req : Option Nat) : Nat :=
  Nat.max 1 (Nat.min (workerCap cpuCount req) (Nat.max 1 fileCount))

private theorem cpuCap_ge_one (cpuCount : Nat) : 1 <= cpuCap cpuCount := by
  unfold cpuCap
  exact Nat.le_max_left 1 _

private theorem cpuCap_le_globalCap (cpuCount : Nat) : cpuCap cpuCount <= globalWorkerCap := by
  unfold cpuCap globalWorkerCap
  have h1 : 1 <= 4 := by omega
  have h2 : Nat.min 4 (effectiveCpus cpuCount) <= 4 := Nat.min_le_left 4 _
  exact Nat.max_le.mpr ⟨h1, h2⟩

theorem resolveLeanMaxWorkers_ge_one (fileCount cpuCount : Nat) (req : Option Nat) :
    1 <= resolveLeanMaxWorkers fileCount cpuCount req := by
  unfold resolveLeanMaxWorkers
  exact Nat.le_max_left 1 _

private theorem workerCap_le_cpuCap (cpuCount : Nat) (req : Option Nat) :
    workerCap cpuCount req <= cpuCap cpuCount := by
  unfold workerCap
  have hc1 : 1 <= cpuCap cpuCount := cpuCap_ge_one cpuCount
  cases req with
  | none => exact Nat.le_refl _
  | some r =>
    by_cases hr : r >= 1
    · simp only [hr, ↓reduceIte]
      exact Nat.max_le.mpr ⟨hc1, Nat.min_le_left _ _⟩
    · simp only [hr, ↓reduceIte]
      exact Nat.le_refl _

theorem resolveLeanMaxWorkers_le_cpuCap (fileCount cpuCount : Nat) (req : Option Nat) :
    resolveLeanMaxWorkers fileCount cpuCount req <= cpuCap cpuCount := by
  unfold resolveLeanMaxWorkers
  have hc1 : 1 <= cpuCap cpuCount := cpuCap_ge_one cpuCount
  have hmin : Nat.min (workerCap cpuCount req) (Nat.max 1 fileCount) <= cpuCap cpuCount :=
    Nat.le_trans (Nat.min_le_left _ _) (workerCap_le_cpuCap cpuCount req)
  exact Nat.max_le.mpr ⟨hc1, hmin⟩

theorem resolveLeanMaxWorkers_le_globalCap (fileCount cpuCount : Nat) (req : Option Nat) :
    resolveLeanMaxWorkers fileCount cpuCount req <= globalWorkerCap :=
  Nat.le_trans (resolveLeanMaxWorkers_le_cpuCap fileCount cpuCount req) (cpuCap_le_globalCap cpuCount)

theorem resolveLeanMaxWorkers_le_fileCount
    (fileCount cpuCount : Nat) (req : Option Nat) (hf : 1 <= fileCount) :
    resolveLeanMaxWorkers fileCount cpuCount req <= fileCount := by
  unfold resolveLeanMaxWorkers
  have hsf : Nat.max 1 fileCount = fileCount := Nat.max_eq_right hf
  rw [hsf]
  exact Nat.max_le.mpr ⟨hf, Nat.min_le_right _ _⟩

theorem resolveLeanMaxWorkers_2vcpu_override_bounded (fileCount : Nat) (req : Option Nat) :
    resolveLeanMaxWorkers fileCount 2 req <= 2 := by
  have h := resolveLeanMaxWorkers_le_cpuCap fileCount 2 req
  have hc : cpuCap 2 = 2 := by rfl
  rw [hc] at h
  exact h

/-! ## 2. Bound Merkle Timestamp & Trusted Signer Pinning Gate -/

inductive MerkleRejectReason where
  | legacyUnboundVersion
  | invalidOrTamperedTimestamp
  | timestampOutOfWindow
  | untrustedSigner
  | invalidSignature
  | invalidMerkleRoot
  deriving DecidableEq, Repr

inductive MerkleVerdict where
  | accept
  | reject (reason : MerkleRejectReason)
  deriving DecidableEq, Repr

structure MerkleVerifyInput where
  isV11BoundPayload : Bool
  signedAtBoundAndValid : Bool
  timestampWithinWindow : Bool
  signerTrusted : Bool
  allowUntrusted : Bool
  sigValid : Bool
  merkleRootValid : Bool
  deriving DecidableEq, Repr

def verifyMerkleReceipt (inp : MerkleVerifyInput) : MerkleVerdict :=
  if !inp.isV11BoundPayload then
    .reject .legacyUnboundVersion
  else if !inp.signedAtBoundAndValid then
    .reject .invalidOrTamperedTimestamp
  else if !inp.timestampWithinWindow then
    .reject .timestampOutOfWindow
  else if !inp.allowUntrusted && !inp.signerTrusted then
    .reject .untrustedSigner
  else if !inp.sigValid then
    .reject .invalidSignature
  else if !inp.merkleRootValid then
    .reject .invalidMerkleRoot
  else
    .accept

theorem merkle_verify_rejects_legacy_v1
    (inp : MerkleVerifyInput) (hLeg : inp.isV11BoundPayload = false) :
    verifyMerkleReceipt inp ≠ .accept := by
  unfold verifyMerkleReceipt
  rw [hLeg]
  intro hContra
  cases hContra

theorem merkle_verify_rejects_tampered_timestamp
    (inp : MerkleVerifyInput) (hTs : inp.signedAtBoundAndValid = false) :
    verifyMerkleReceipt inp ≠ .accept := by
  unfold verifyMerkleReceipt
  cases inp.isV11BoundPayload <;> simp [hTs]

theorem merkle_verify_rejects_expired_or_future
    (inp : MerkleVerifyInput) (hWin : inp.timestampWithinWindow = false) :
    verifyMerkleReceipt inp ≠ .accept := by
  unfold verifyMerkleReceipt
  cases inp.isV11BoundPayload <;> cases inp.signedAtBoundAndValid <;> simp [hWin]

theorem merkle_verify_rejects_untrusted_signer
    (inp : MerkleVerifyInput)
    (hNoOpt : inp.allowUntrusted = false)
    (hUntrusted : inp.signerTrusted = false) :
    verifyMerkleReceipt inp ≠ .accept := by
  unfold verifyMerkleReceipt
  cases inp.isV11BoundPayload <;>
    cases inp.signedAtBoundAndValid <;>
    cases inp.timestampWithinWindow <;>
    simp [hNoOpt, hUntrusted]

theorem merkle_verify_accept_implies_all_invariants
    (inp : MerkleVerifyInput) (hAcc : verifyMerkleReceipt inp = .accept) :
    inp.isV11BoundPayload = true ∧
    inp.signedAtBoundAndValid = true ∧
    inp.timestampWithinWindow = true ∧
    (inp.signerTrusted = true ∨ inp.allowUntrusted = true) ∧
    inp.sigValid = true ∧
    inp.merkleRootValid = true := by
  unfold verifyMerkleReceipt at hAcc
  cases h1 : inp.isV11BoundPayload <;>
    cases h2 : inp.signedAtBoundAndValid <;>
    cases h3 : inp.timestampWithinWindow <;>
    cases h4 : inp.allowUntrusted <;>
    cases h5 : inp.signerTrusted <;>
    cases h6 : inp.sigValid <;>
    cases h7 : inp.merkleRootValid <;>
    simp [h1, h2, h3, h4, h5, h6, h7] at hAcc
  · exact ⟨rfl, rfl, rfl, Or.inl rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, Or.inr rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, Or.inl rfl, rfl, rfl⟩

#print axioms resolveLeanMaxWorkers_ge_one
#print axioms resolveLeanMaxWorkers_le_cpuCap
#print axioms resolveLeanMaxWorkers_le_globalCap
#print axioms resolveLeanMaxWorkers_le_fileCount
#print axioms resolveLeanMaxWorkers_2vcpu_override_bounded
#print axioms merkle_verify_rejects_legacy_v1
#print axioms merkle_verify_rejects_tampered_timestamp
#print axioms merkle_verify_rejects_expired_or_future
#print axioms merkle_verify_rejects_untrusted_signer
#print axioms merkle_verify_accept_implies_all_invariants

end ProofGateP0WorkerCapAndMerkleSignerSoundness
