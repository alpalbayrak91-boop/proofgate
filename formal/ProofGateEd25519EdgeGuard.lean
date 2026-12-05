-- SPDX-License-Identifier: MIT
/-
  ProofGateEd25519EdgeGuard.lean
  Kaynak: EYLEM-34466-12011950 (BLG-B827DF37 / HIBRIT-KESIF-202611301235-E2C329)
  ProofGate Ed25519 Edge Guard (RFC 8032 Bolum 5.1.7) ve 5-Ajan Kuorum Esigi Modulu
  Saf Lean 4 Init cekirdegi (dis bagimlilik yok).
  Yapisal teoremler semboliktir; yalnizca en alttaki iki sabit binom esigi teoreminde
  decide ile sonlu dogal sayi polinomsal kontrolu yapilmistir.
-/

namespace ProofGate.Ed25519EdgeGuard

/-- Curve25519 taban cismi asal sayisi: 2^255 - 19 -/
def P25519 : Nat := (2 ^ 255) - 19

/-- Ed25519 asal altgrup mertebesi L (RFC 8032 Bolum 5.1) -/
def L25519 : Nat := (2 ^ 252) + 27742317777372353535851937790883648493

/-- Little-endian bayt dizisini dogal sayiya donusturur. -/
def decodeLE : List UInt8 -> Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * decodeLE bs

/-- Son bayttaki 7. isaret bitini temizleyerek 255-bit y koordinat baytlarini verir. -/
def maskSignBitLast : List UInt8 -> List UInt8
  | [] => []
  | [last] => [last &&& 127]
  | b :: bs => b :: maskSignBitLast bs

def decodePublicKeyY (pk : List UInt8) : Nat :=
  decodeLE (maskSignBitLast pk)

def extractSignBit (pk : List UInt8) : UInt8 :=
  match pk.getLast? with
  | none => 0
  | some last => (last >>> 7) &&& 1

/-- Imzali Temporal KG kenar paketi -/
structure SignedEdgePacket where
  src : Nat
  dst : Nat
  polarity : Int       -- +1 (destek) veya -1 (celiski)
  weightMilli : Nat    -- (0, 1000] araliginda olcekli tam sayi agirlik
  timestampMs : Nat
  publicKey : List UInt8   -- 32 bayt
  sigR : List UInt8        -- 32 bayt
  sigS : List UInt8        -- 32 bayt
  payloadHash : List UInt8
  deriving Repr, DecidableEq

/-- Sinir bekcisi durumu -/
structure GuardState where
  numNodes : Nat
  lastTimestampMs : Nat
  maxSkewTimestampMs : Nat
  acceptedCount : Nat
  deriving Repr, DecidableEq

/-- Eliptik egri dogrulama arka ucu arayuzu (libsodium / FFI baglantisi icin) -/
structure CurveVerifier where
  verifyEq : List UInt8 -> List UInt8 -> List UInt8 -> List UInt8 -> Bool

/-- Hata siniflari -/
inductive GuardError where
  | InvalidPublicKeyLength
  | InvalidSigRLength
  | InvalidSigSLength
  | NonCanonicalPublicKeyY
  | NeutralIdentityPublicKey
  | NonCanonicalScalarS
  | NodeOutOfRange
  | InvalidPolarity
  | InvalidWeight
  | ReplayOrStaleTimestamp
  | FutureClockSkew
  | InvalidCurveSignature
  deriving Repr, DecidableEq

/-- Kanonik RFC 8032 + Temporal KG sinir bekcisi -/
def verifyEdgePacket (verifier : CurveVerifier) (st : GuardState) (pkt : SignedEdgePacket) :
    Except GuardError GuardState :=
  if pkt.publicKey.length ≠ 32 then
    Except.error GuardError.InvalidPublicKeyLength
  else if pkt.sigR.length ≠ 32 then
    Except.error GuardError.InvalidSigRLength
  else if pkt.sigS.length ≠ 32 then
    Except.error GuardError.InvalidSigSLength
  else if ¬ (decodePublicKeyY pkt.publicKey < P25519) then
    Except.error GuardError.NonCanonicalPublicKeyY
  else if decodePublicKeyY pkt.publicKey = 1 ∧ extractSignBit pkt.publicKey = 0 then
    Except.error GuardError.NeutralIdentityPublicKey
  else if ¬ (decodeLE pkt.sigS < L25519) then
    Except.error GuardError.NonCanonicalScalarS
  else if ¬ (pkt.src < st.numNodes ∧ pkt.dst < st.numNodes) then
    Except.error GuardError.NodeOutOfRange
  else if ¬ (pkt.polarity = 1 ∨ pkt.polarity = -1) then
    Except.error GuardError.InvalidPolarity
  else if ¬ (0 < pkt.weightMilli ∧ pkt.weightMilli ≤ 1000) then
    Except.error GuardError.InvalidWeight
  else if ¬ (st.lastTimestampMs < pkt.timestampMs) then
    Except.error GuardError.ReplayOrStaleTimestamp
  else if ¬ (pkt.timestampMs ≤ st.maxSkewTimestampMs) then
    Except.error GuardError.FutureClockSkew
  else if verifier.verifyEq pkt.publicKey pkt.sigR pkt.sigS pkt.payloadHash = false then
    Except.error GuardError.InvalidCurveSignature
  else
    Except.ok {
      st with
      lastTimestampMs := pkt.timestampMs
      acceptedCount := st.acceptedCount + 1
    }

/-- Yardimci: if c then Except.error e else rest = Except.ok v ise ¬ c ve rest = Except.ok v. -/
private theorem ite_error_eq_ok {α β : Type} {c : Prop} [Decidable c]
    {e : α} {rest : Except α β} {v : β}
    (h : (if c then Except.error e else rest) = Except.ok v) :
    ¬ c ∧ rest = Except.ok v := by
  split at h
  · cases h
  · rename_i hc
    exact ⟨hc, h⟩

/-- Yardimci: Bool degeri false degilse true olur. -/
private theorem bool_eq_true_of_ne_false {b : Bool} (h : b ≠ false) : b = true := by
  cases b
  · exact absurd rfl h
  · rfl

/-- Sembolik saglamlik teoremi: Kabul edilen her paket kanonik S < L25519, y < P25519,
    etkisiz eleman olmadigi, dugum siniri, kutup, agirlik, kesin artan zaman damgasi
    ve egri dogrulama kosullarini saglar. -/
theorem verifyEdgePacket_sound
    (verifier : CurveVerifier) (st st' : GuardState) (pkt : SignedEdgePacket)
    (hOk : verifyEdgePacket verifier st pkt = Except.ok st') :
    pkt.publicKey.length = 32 ∧
    pkt.sigR.length = 32 ∧
    pkt.sigS.length = 32 ∧
    decodePublicKeyY pkt.publicKey < P25519 ∧
    ¬ (decodePublicKeyY pkt.publicKey = 1 ∧ extractSignBit pkt.publicKey = 0) ∧
    decodeLE pkt.sigS < L25519 ∧
    pkt.src < st.numNodes ∧
    pkt.dst < st.numNodes ∧
    (pkt.polarity = 1 ∨ pkt.polarity = -1) ∧
    (0 < pkt.weightMilli ∧ pkt.weightMilli ≤ 1000) ∧
    st.lastTimestampMs < pkt.timestampMs ∧
    pkt.timestampMs ≤ st.maxSkewTimestampMs ∧
    verifier.verifyEq pkt.publicKey pkt.sigR pkt.sigS pkt.payloadHash = true ∧
    st'.lastTimestampMs = pkt.timestampMs ∧
    st'.acceptedCount = st.acceptedCount + 1 := by
  dsimp only [verifyEdgePacket] at hOk
  obtain ⟨hPkLen, hOk⟩ := ite_error_eq_ok hOk
  obtain ⟨hRLen, hOk⟩ := ite_error_eq_ok hOk
  obtain ⟨hSLen, hOk⟩ := ite_error_eq_ok hOk
  obtain ⟨hPkY, hOk⟩ := ite_error_eq_ok hOk
  obtain ⟨hNotId, hOk⟩ := ite_error_eq_ok hOk
  obtain ⟨hScalarS, hOk⟩ := ite_error_eq_ok hOk
  obtain ⟨hNodes, hOk⟩ := ite_error_eq_ok hOk
  obtain ⟨hPol, hOk⟩ := ite_error_eq_ok hOk
  obtain ⟨hWeight, hOk⟩ := ite_error_eq_ok hOk
  obtain ⟨hReplay, hOk⟩ := ite_error_eq_ok hOk
  obtain ⟨hSkew, hOk⟩ := ite_error_eq_ok hOk
  obtain ⟨hCurve, hOk⟩ := ite_error_eq_ok hOk
  cases hOk
  have hPkLen' : pkt.publicKey.length = 32 := Decidable.of_not_not hPkLen
  have hRLen' : pkt.sigR.length = 32 := Decidable.of_not_not hRLen
  have hSLen' : pkt.sigS.length = 32 := Decidable.of_not_not hSLen
  have hPkY' : decodePublicKeyY pkt.publicKey < P25519 := Decidable.of_not_not hPkY
  have hScalarS' : decodeLE pkt.sigS < L25519 := Decidable.of_not_not hScalarS
  have hNodes' : pkt.src < st.numNodes ∧ pkt.dst < st.numNodes := Decidable.of_not_not hNodes
  have hPol' : pkt.polarity = 1 ∨ pkt.polarity = -1 := Decidable.of_not_not hPol
  have hWeight' : 0 < pkt.weightMilli ∧ pkt.weightMilli ≤ 1000 := Decidable.of_not_not hWeight
  have hReplay' : st.lastTimestampMs < pkt.timestampMs := Decidable.of_not_not hReplay
  have hSkew' : pkt.timestampMs ≤ st.maxSkewTimestampMs := Decidable.of_not_not hSkew
  have hCurve' : verifier.verifyEq pkt.publicKey pkt.sigR pkt.sigS pkt.payloadHash = true :=
    bool_eq_true_of_ne_false hCurve
  exact ⟨hPkLen', hRLen', hSLen', hPkY', hNotId, hScalarS', hNodes'.1, hNodes'.2,
    hPol', hWeight', hReplay', hSkew', hCurve', rfl, rfl⟩

/-- Sembolik esneklik (malleability) red teoremi: S >= L25519 olan hicbir paket kabul edilemez. -/
theorem rejects_malleable_scalar_S
    (verifier : CurveVerifier) (st st' : GuardState) (pkt : SignedEdgePacket)
    (hMalleable : L25519 ≤ decodeLE pkt.sigS) :
    verifyEdgePacket verifier st pkt ≠ Except.ok st' := by
  intro hOk
  have hSound := verifyEdgePacket_sound verifier st st' pkt hOk
  have hLt : decodeLE pkt.sigS < L25519 := hSound.2.2.2.2.2.1
  exact Nat.not_le_of_gt hLt hMalleable

/-- Sembolik kanonik olmayan y koordinati red teoremi: y >= P25519 olan paket kabul edilemez. -/
theorem rejects_noncanonical_public_key_y
    (verifier : CurveVerifier) (st st' : GuardState) (pkt : SignedEdgePacket)
    (hNonCanon : P25519 ≤ decodePublicKeyY pkt.publicKey) :
    verifyEdgePacket verifier st pkt ≠ Except.ok st' := by
  intro hOk
  have hSound := verifyEdgePacket_sound verifier st st' pkt hOk
  have hLt : decodePublicKeyY pkt.publicKey < P25519 := hSound.2.2.2.1
  exact Nat.not_le_of_gt hLt hNonCanon

/-- Sembolik etkisiz eleman (neutral identity) red teoremi: (y=1, sign=0) kabul edilemez. -/
theorem rejects_neutral_identity_public_key
    (verifier : CurveVerifier) (st st' : GuardState) (pkt : SignedEdgePacket)
    (hId : decodePublicKeyY pkt.publicKey = 1 ∧ extractSignBit pkt.publicKey = 0) :
    verifyEdgePacket verifier st pkt ≠ Except.ok st' := by
  intro hOk
  have hSound := verifyEdgePacket_sound verifier st st' pkt hOk
  exact hSound.2.2.2.2.1 hId

/-- Sembolik tekrar/bayat zaman damgasi (replay) red teoremi: timestampMs <= lastTimestampMs kabul edilemez. -/
theorem rejects_replay_or_stale_timestamp
    (verifier : CurveVerifier) (st st' : GuardState) (pkt : SignedEdgePacket)
    (hStale : pkt.timestampMs ≤ st.lastTimestampMs) :
    verifyEdgePacket verifier st pkt ≠ Except.ok st' := by
  intro hOk
  have hSound := verifyEdgePacket_sound verifier st st' pkt hOk
  have hLt : st.lastTimestampMs < pkt.timestampMs := hSound.2.2.2.2.2.2.2.2.2.2.1
  exact Nat.not_le_of_gt hLt hStale

/-- Sembolik monoton zaman ilerlemesi teoremi: Kabul sonrasi lastTimestampMs kesin artar. -/
theorem strict_timestamp_progress
    (verifier : CurveVerifier) (st st' : GuardState) (pkt : SignedEdgePacket)
    (hOk : verifyEdgePacket verifier st pkt = Except.ok st') :
    st.lastTimestampMs < st'.lastTimestampMs := by
  have hSound := verifyEdgePacket_sound verifier st st' pkt hOk
  have hLt : st.lastTimestampMs < pkt.timestampMs := hSound.2.2.2.2.2.2.2.2.2.2.1
  have hEq : st'.lastTimestampMs = pkt.timestampMs := hSound.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [hEq]
  exact hLt

/-- 5 bagimsiz ajanin tek tur cogunluk oylamasi payi (payda = 1000^5 = 10^15):
    P(Majority) = (p^5 + 5 * p^4 * q + 10 * p^3 * q^2) / 1000^5 -/
def fiveAgentMajorityNum (pMilli : Nat) : Nat :=
  let qMilli := 1000 - pMilli
  (pMilli ^ 5) + 5 * (pMilli ^ 4) * qMilli + 10 * (pMilli ^ 3) * (qMilli ^ 2)

/-- ACIK BEYAN: Asagidaki iki sabit esik kontrolu sonlu dogal sayi polinomsal hesabi
    oldugundan decide taktigini kullanir.
    p = 811/1000 icin P(Majority) = 950180185135306 / 10^15 >= 95/100. -/
theorem five_agent_quorum_811_passes :
    fiveAgentMajorityNum 811 ≥ 950000000000000 := by
  decide

/-- p = 810/1000 icin P(Majority) = 949472490600000 / 10^15 < 95/100 (keskin alt sinir). -/
theorem five_agent_quorum_810_fails :
    fiveAgentMajorityNum 810 < 950000000000000 := by
  decide

end ProofGate.Ed25519EdgeGuard
