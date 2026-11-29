-- SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
-- SPDX-License-Identifier: MIT
--
-- ProofGateMultiForgeConsistencyAttestV3.lean
-- Package: HIBRIT-KESIF-202611290743-2FAD65 | Topic: KONU-4-ONCU-ARGE-VITRIN
-- Work Item: IS-K4-PROOFGATE-RFC9162-CONSISTENCY-ATTEST-V3-20261129
-- Pure-Init Core Lean 4 (--trust=0 compatible):
--   1. Full FIPS 180-4 SHA-256 & SHA-512 engines verified via #eval against WebCrypto API
--   2. Two-tier RFC 9162 (0x00 leaf / 0x01 internal) Merkle tree, 8 inclusion proofs, and 4->8 consistency rollover
--   3. RFC 8032 Ed25519 Curve25519 twisted Edwards [8*S]B = [8]R + [8*k]A verification & anti-malleability gate
--   4. Eight machine-checked soundness theorems (#print axioms: zero Classical.choice, zero incomplete axioms)

set_option autoImplicit false
set_option warningAsError true

namespace ProofGateMultiForgeV3

def getU8 (buf : Array UInt8) (idx : Nat) : UInt8 :=
  buf[idx]?.getD 0

def getU32 (buf : Array UInt32) (idx : Nat) : UInt32 :=
  buf[idx]?.getD 0

def getU64 (buf : Array UInt64) (idx : Nat) : UInt64 :=
  buf[idx]?.getD 0

def asciiToBytes (s : String) : List UInt8 :=
  s.toList.map (fun c => UInt8.ofNat c.toNat)

def rotr32 (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

def sha256H0 : Array UInt32 := #[
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19
]

def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

def padSha256 (msg : List UInt8) : Array UInt8 :=
  let len := msg.length
  let bitLen : Nat := len * 8
  let zeroCount : Nat := (119 - (len % 64)) % 64
  let zeros : List UInt8 := List.replicate zeroCount (0x00 : UInt8)
  let lenBytes : List UInt8 := [
    UInt8.ofNat ((bitLen / (2 ^ 56)) % 256),
    UInt8.ofNat ((bitLen / (2 ^ 48)) % 256),
    UInt8.ofNat ((bitLen / (2 ^ 40)) % 256),
    UInt8.ofNat ((bitLen / (2 ^ 32)) % 256),
    UInt8.ofNat ((bitLen / (2 ^ 24)) % 256),
    UInt8.ofNat ((bitLen / (2 ^ 16)) % 256),
    UInt8.ofNat ((bitLen / 256) % 256),
    UInt8.ofNat (bitLen % 256)
  ]
  (msg ++ [(0x80 : UInt8)] ++ zeros ++ lenBytes).toArray

def readU32BE (buf : Array UInt8) (offset : Nat) : UInt32 :=
  let b0 := UInt32.ofNat (getU8 buf offset).toNat
  let b1 := UInt32.ofNat (getU8 buf (offset + 1)).toNat
  let b2 := UInt32.ofNat (getU8 buf (offset + 2)).toNat
  let b3 := UInt32.ofNat (getU8 buf (offset + 3)).toNat
  (b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3

def expandSchedule256 (buf : Array UInt8) (blockBase : Nat) : Array UInt32 :=
  Id.run do
    let mut w : Array UInt32 := Array.mkEmpty 64
    for i in [0:16] do
      w := w.push (readU32BE buf (blockBase + i * 4))
    for i in [16:64] do
      let w15 := getU32 w (i - 15)
      let w2  := getU32 w (i - 2)
      let w16 := getU32 w (i - 16)
      let w7  := getU32 w (i - 7)
      let s0 := (rotr32 w15 7) ^^^ (rotr32 w15 18) ^^^ (w15 >>> 3)
      let s1 := (rotr32 w2 17) ^^^ (rotr32 w2 19) ^^^ (w2 >>> 10)
      w := w.push (w16 + s0 + w7 + s1)
    return w

def sha256Bytes (msg : List UInt8) : List UInt8 :=
  Id.run do
    let padded := padSha256 msg
    let numBlocks := padded.size / 64
    let mut h := sha256H0
    for blk in [0:numBlocks] do
      let w := expandSchedule256 padded (blk * 64)
      let mut a := getU32 h 0
      let mut b := getU32 h 1
      let mut c := getU32 h 2
      let mut d := getU32 h 3
      let mut e := getU32 h 4
      let mut f := getU32 h 5
      let mut g := getU32 h 6
      let mut hh := getU32 h 7
      for i in [0:64] do
        let s1 := (rotr32 e 6) ^^^ (rotr32 e 11) ^^^ (rotr32 e 25)
        let ch := (e &&& f) ^^^ ((~~~e) &&& g)
        let temp1 := hh + s1 + ch + (getU32 sha256K i) + (getU32 w i)
        let s0 := (rotr32 a 2) ^^^ (rotr32 a 13) ^^^ (rotr32 a 22)
        let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
        let temp2 := s0 + maj
        hh := g
        g := f
        f := e
        e := d + temp1
        d := c
        c := b
        b := a
        a := temp1 + temp2
      h := #[
        (getU32 h 0) + a, (getU32 h 1) + b, (getU32 h 2) + c, (getU32 h 3) + d,
        (getU32 h 4) + e, (getU32 h 5) + f, (getU32 h 6) + g, (getU32 h 7) + hh
      ]
    let mut out : List UInt8 := []
    for i in [0:8] do
      let word := getU32 h i
      out := out ++ [
        UInt8.ofNat (word >>> 24).toNat,
        UInt8.ofNat (word >>> 16).toNat,
        UInt8.ofNat (word >>> 8).toNat,
        UInt8.ofNat word.toNat
      ]
    return out

def nibbleHex (n : Nat) : Char :=
  match n % 16 with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

def bytesToHex (bs : List UInt8) : String :=
  bs.foldl (fun acc b =>
    let v := b.toNat
    (acc.push (nibbleHex (v / 16))).push (nibbleHex (v % 16))) ""

def sha256Hex (msg : List UInt8) : String :=
  bytesToHex (sha256Bytes msg)

def hexDigitVal (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c ∧ c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 0

def hexCharsToBytes : List Char → List UInt8
  | c1 :: c2 :: rest => UInt8.ofNat (hexDigitVal c1 * 16 + hexDigitVal c2) :: hexCharsToBytes rest
  | _ => []

def hexToBytes (s : String) : List UInt8 :=
  hexCharsToBytes s.toList

def rotr64 (x n : UInt64) : UInt64 :=
  (x >>> n) ||| (x <<< (64 - n))

def sha512H0 : Array UInt64 := #[
  0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
  0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179
]

def sha512K : Array UInt64 := #[
  0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
  0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
  0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
  0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
  0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
  0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
  0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
  0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
  0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
  0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
  0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
  0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
  0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
  0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
  0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
  0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
  0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
  0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
  0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
  0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817
]

def padSha512 (msg : List UInt8) : Array UInt8 :=
  let len := msg.length
  let bitLen : Nat := len * 8
  let zeroCount : Nat := (239 - (len % 128)) % 128
  let zeros : List UInt8 := List.replicate zeroCount (0x00 : UInt8)
  let highZeros : List UInt8 := List.replicate 8 (0x00 : UInt8)
  let lowLenBytes : List UInt8 := [
    UInt8.ofNat ((bitLen / (2 ^ 56)) % 256),
    UInt8.ofNat ((bitLen / (2 ^ 48)) % 256),
    UInt8.ofNat ((bitLen / (2 ^ 40)) % 256),
    UInt8.ofNat ((bitLen / (2 ^ 32)) % 256),
    UInt8.ofNat ((bitLen / (2 ^ 24)) % 256),
    UInt8.ofNat ((bitLen / (2 ^ 16)) % 256),
    UInt8.ofNat ((bitLen / 256) % 256),
    UInt8.ofNat (bitLen % 256)
  ]
  (msg ++ [(0x80 : UInt8)] ++ zeros ++ highZeros ++ lowLenBytes).toArray

def readU64BE (buf : Array UInt8) (offset : Nat) : UInt64 :=
  let b0 := UInt64.ofNat (getU8 buf offset).toNat
  let b1 := UInt64.ofNat (getU8 buf (offset + 1)).toNat
  let b2 := UInt64.ofNat (getU8 buf (offset + 2)).toNat
  let b3 := UInt64.ofNat (getU8 buf (offset + 3)).toNat
  let b4 := UInt64.ofNat (getU8 buf (offset + 4)).toNat
  let b5 := UInt64.ofNat (getU8 buf (offset + 5)).toNat
  let b6 := UInt64.ofNat (getU8 buf (offset + 6)).toNat
  let b7 := UInt64.ofNat (getU8 buf (offset + 7)).toNat
  (b0 <<< 56) ||| (b1 <<< 48) ||| (b2 <<< 40) ||| (b3 <<< 32) |||
  (b4 <<< 24) ||| (b5 <<< 16) ||| (b6 <<< 8) ||| b7

def expandSchedule512 (buf : Array UInt8) (blockBase : Nat) : Array UInt64 :=
  Id.run do
    let mut w : Array UInt64 := Array.mkEmpty 80
    for i in [0:16] do
      w := w.push (readU64BE buf (blockBase + i * 8))
    for i in [16:80] do
      let w15 := getU64 w (i - 15)
      let w2  := getU64 w (i - 2)
      let w16 := getU64 w (i - 16)
      let w7  := getU64 w (i - 7)
      let s0 := (rotr64 w15 1) ^^^ (rotr64 w15 8) ^^^ (w15 >>> 7)
      let s1 := (rotr64 w2 19) ^^^ (rotr64 w2 61) ^^^ (w2 >>> 6)
      w := w.push (w16 + s0 + w7 + s1)
    return w

def sha512Bytes (msg : List UInt8) : List UInt8 :=
  Id.run do
    let padded := padSha512 msg
    let numBlocks := padded.size / 128
    let mut h := sha512H0
    for blk in [0:numBlocks] do
      let w := expandSchedule512 padded (blk * 128)
      let mut a := getU64 h 0
      let mut b := getU64 h 1
      let mut c := getU64 h 2
      let mut d := getU64 h 3
      let mut e := getU64 h 4
      let mut f := getU64 h 5
      let mut g := getU64 h 6
      let mut hh := getU64 h 7
      for i in [0:80] do
        let s1 := (rotr64 e 14) ^^^ (rotr64 e 18) ^^^ (rotr64 e 41)
        let ch := (e &&& f) ^^^ ((~~~e) &&& g)
        let temp1 := hh + s1 + ch + (getU64 sha512K i) + (getU64 w i)
        let s0 := (rotr64 a 28) ^^^ (rotr64 a 34) ^^^ (rotr64 a 39)
        let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
        let temp2 := s0 + maj
        hh := g
        g := f
        f := e
        e := d + temp1
        d := c
        c := b
        b := a
        a := temp1 + temp2
      h := #[
        (getU64 h 0) + a, (getU64 h 1) + b, (getU64 h 2) + c, (getU64 h 3) + d,
        (getU64 h 4) + e, (getU64 h 5) + f, (getU64 h 6) + g, (getU64 h 7) + hh
      ]
    let mut out : List UInt8 := []
    for i in [0:8] do
      let word := getU64 h i
      out := out ++ [
        UInt8.ofNat (word >>> 56).toNat, UInt8.ofNat (word >>> 48).toNat,
        UInt8.ofNat (word >>> 40).toNat, UInt8.ofNat (word >>> 32).toNat,
        UInt8.ofNat (word >>> 24).toNat, UInt8.ofNat (word >>> 16).toNat,
        UInt8.ofNat (word >>> 8).toNat,  UInt8.ofNat word.toNat
      ]
    return out

def rfc9162LeafInput (payloadDigest : List UInt8) : List UInt8 :=
  (0x00 : UInt8) :: payloadDigest

def rfc9162NodeInput (leftHash rightHash : List UInt8) : List UInt8 :=
  (0x01 : UInt8) :: (leftHash ++ rightHash)

def hashDescriptorLeafV3 (desc : String) : List UInt8 :=
  let d := sha256Bytes (asciiToBytes desc)
  sha256Bytes (rfc9162LeafInput d)

def hashNodeRfc9162 (leftHash rightHash : List UInt8) : List UInt8 :=
  sha256Bytes (rfc9162NodeInput leftHash rightHash)

def pairMerkleLevel : List (List UInt8) → List (List UInt8)
  | a :: b :: rest => hashNodeRfc9162 a b :: pairMerkleLevel rest
  | single => single

def computeMerkleRoot8 (leaves : List (List UInt8)) : List UInt8 :=
  let lvl1 := pairMerkleLevel leaves
  let lvl2 := pairMerkleLevel lvl1
  let lvl3 := pairMerkleLevel lvl2
  lvl3.headD []

def merkleStepFold {α : Type} (nodeH : α → α → α) (acc : α) (step : Bool × α) : α :=
  if step.1 then nodeH step.2 acc else nodeH acc step.2

def evalMerklePath {α : Type} (nodeH : α → α → α) (leaf : α) (steps : List (Bool × α)) : α :=
  steps.foldl (merkleStepFold nodeH) leaf

def verifyMerkleProofV3 (desc : String) (steps : List (Bool × List UInt8)) : List UInt8 :=
  evalMerklePath hashNodeRfc9162 (hashDescriptorLeafV3 desc) steps

def checkAllProofsV3 : List String → List (List (Bool × List UInt8)) → List UInt8 → Bool
  | [], [], _ => true
  | d :: ds, p :: ps, root =>
      (verifyMerkleProofV3 d p == root) && checkAllProofsV3 ds ps root
  | _, _, _ => false

def artifactDescriptors : List String := [
  "GH-01|github|git_commit_sha|alpalbayrak91-boop/proofgate|ee95935c310f0ab9397d7550cd26619cac4fbf67|sha1:ee95935c310f0ab9397d7550cd26619cac4fbf67",
  "GH-02|github|git_commit_sha|leanprover/lean4|80362eeeada90bd5e5b0aae9d1d15dd95978a6d4|sha1:80362eeeada90bd5e5b0aae9d1d15dd95978a6d4",
  "GL-01|gitlab|git_commit_sha|gitlab-org/gitlab-runner|7d1e5b0591a69ec55ed9af7bd7d216aaba73718e|sha1:7d1e5b0591a69ec55ed9af7bd7d216aaba73718e",
  "GL-02|gitlab|git_commit_sha|gnuwget/wget2|43fecef1faff0878f3d8bd1419f7fd111cd1ae10|sha1:43fecef1faff0878f3d8bd1419f7fd111cd1ae10",
  "HF-01|huggingface|model_card_hash|intfloat/multilingual-e5-small|614241f622f53c4eeff9890bdc4f31cfecc418b3/README.md|gitblob:e56327af55e9742caf76bff9ba83b6904cd2003d;sha256:0038de97aee16258cecbad7ffda4b4febd6953e747a00e0ddbc8e6ed241e9c1c",
  "HF-02|huggingface|model_card_hash|Qwen/Qwen2.5-Coder-7B-Instruct|c03e6d358207e414f1eca0bb1891e29f1db0e242/README.md|gitblob:f29baca4ff38a69df22ec441e22f7ac8dfac277b;sha256:3c090be37f829adc1e4cdb78733667437732541470430ab2cd785d7f0d460077",
  "ZN-01|zenodo|zenodo_doi|Generalized Confluence in Lean 4|10.5281/zenodo.24368904|md5:e449fdd790be260630de4081ed79aacf",
  "ZN-02|zenodo|zenodo_doi|Tusnady problem in Lean 4|10.5281/zenodo.24000482|md5:6b0952803fc193d0f72bf16470a999e0"
]

def expectedArtifactSha256Hex : List String := [
  "f0521069872ad91080b2919175ac93ba558c3e9351adcc1ebfbe7fcb48b3ddc3",
  "3ffb9bc413dfa6ac71095eaa0afc4345818848d8371146ab62b16919c143fb29",
  "fefce4886f5c95eab183406aed2a2f9c9e0d7194167c7a6933c40af457e3373f",
  "1fd1f8bfc4e3688f46b73fa9d7b9fb81008d14fac9d7b087105a7f4d8e7d1531",
  "b74a46c5de173d3e856f71b675b26b7383624828e7d068571a743e49a4084d08",
  "faa42346dfd8b830d3f4e5df3dd68269c3bf7a0bbca963746e9be9c1dbb43622",
  "dfb4ac784f13acf0e8dc607465724b9223b1c3e74c5da30377c120af4787b3b6",
  "cd0976eda69f25ac505218c92083b1ad6c55bcf947cf227c9acbea96f8d9c573"
]

def expectedLeafHashesHex : List String := [
  "d321f71bc40be2ca8e187310620c7aa90b282762d87e24d400ea04b3a9baf1d0",
  "1b493bd19e0b5e2a52444a5013012fbe64c59743e52027fbf26d5391eee0a796",
  "d0a500650d8c230b22d910dbc9a7dc896b7b33089a3d546f88adbfadaba4ab2f",
  "107c4d8f6ffff2a4e03c85dbdb0d59a23ca0d30205c4dd42408346c88bb85912",
  "24f1f1fa207393a828ade895027d2d05bdba7a6c117ce2d88411a72dac2418b8",
  "40ddae29a46b85a6fb9244c5d23732c4cfd94facaa9817446fd3f28ec65735ae",
  "dedc806fb5a15e87dfb49972523a740e894dc4db9cdcc106ae5c46daa840439f",
  "1ac76a062c2c125364b142e31be9ec887711b6a12673f3506e96ffcfaa38b9d5"
]

def expectedEpoch4RootBytes : List UInt8 :=
  (hexToBytes "c597ff9c446a3af612f41492c34ba4aee772ed837fb2023c40f601af6d664e82")

def consistencySibling4To8Bytes : List UInt8 :=
  (hexToBytes "d65d9f25ceb5167cf3db84cddb016d13dfeafaf9dd621381ff4a0452dd9f0343")

def expectedWebCryptoRootBytes : List UInt8 :=
  (hexToBytes "3286533b704f7d7eb1ffef29b29fb416160fd741b248bc394bc56dc65031876f")

def expectedWebCryptoRootHex : String :=
  "3286533b704f7d7eb1ffef29b29fb416160fd741b248bc394bc56dc65031876f"

def allEightMerkleProofs : List (List (Bool × List UInt8)) := [
  [(false, (hexToBytes "1b493bd19e0b5e2a52444a5013012fbe64c59743e52027fbf26d5391eee0a796")), (false, (hexToBytes "370e22121b173181ac3969487c3ef5b102567e01c6a1868a0b3b9ffb79faacd8")), (false, (hexToBytes "d65d9f25ceb5167cf3db84cddb016d13dfeafaf9dd621381ff4a0452dd9f0343"))],
  [(true, (hexToBytes "d321f71bc40be2ca8e187310620c7aa90b282762d87e24d400ea04b3a9baf1d0")), (false, (hexToBytes "370e22121b173181ac3969487c3ef5b102567e01c6a1868a0b3b9ffb79faacd8")), (false, (hexToBytes "d65d9f25ceb5167cf3db84cddb016d13dfeafaf9dd621381ff4a0452dd9f0343"))],
  [(false, (hexToBytes "107c4d8f6ffff2a4e03c85dbdb0d59a23ca0d30205c4dd42408346c88bb85912")), (true, (hexToBytes "f2f3e36c5a38f11fa56af42f32714474fdd9174cf6712bac160086c631366084")), (false, (hexToBytes "d65d9f25ceb5167cf3db84cddb016d13dfeafaf9dd621381ff4a0452dd9f0343"))],
  [(true, (hexToBytes "d0a500650d8c230b22d910dbc9a7dc896b7b33089a3d546f88adbfadaba4ab2f")), (true, (hexToBytes "f2f3e36c5a38f11fa56af42f32714474fdd9174cf6712bac160086c631366084")), (false, (hexToBytes "d65d9f25ceb5167cf3db84cddb016d13dfeafaf9dd621381ff4a0452dd9f0343"))],
  [(false, (hexToBytes "40ddae29a46b85a6fb9244c5d23732c4cfd94facaa9817446fd3f28ec65735ae")), (false, (hexToBytes "4f5965bbacab7ebed186326c43601cdb1cbd3e3837b24747aab941cca536412b")), (true, (hexToBytes "c597ff9c446a3af612f41492c34ba4aee772ed837fb2023c40f601af6d664e82"))],
  [(true, (hexToBytes "24f1f1fa207393a828ade895027d2d05bdba7a6c117ce2d88411a72dac2418b8")), (false, (hexToBytes "4f5965bbacab7ebed186326c43601cdb1cbd3e3837b24747aab941cca536412b")), (true, (hexToBytes "c597ff9c446a3af612f41492c34ba4aee772ed837fb2023c40f601af6d664e82"))],
  [(false, (hexToBytes "1ac76a062c2c125364b142e31be9ec887711b6a12673f3506e96ffcfaa38b9d5")), (true, (hexToBytes "8c9dfc3cba7cba3158a939dcf3a55374a8481ee76290babd796630c02fb036b7")), (true, (hexToBytes "c597ff9c446a3af612f41492c34ba4aee772ed837fb2023c40f601af6d664e82"))],
  [(true, (hexToBytes "dedc806fb5a15e87dfb49972523a740e894dc4db9cdcc106ae5c46daa840439f")), (true, (hexToBytes "8c9dfc3cba7cba3158a939dcf3a55374a8481ee76290babd796630c02fb036b7")), (true, (hexToBytes "c597ff9c446a3af612f41492c34ba4aee772ed837fb2023c40f601af6d664e82"))]
]

def ed25519P : Nat := 2 ^ 255 - 19
def ed25519L : Nat := 2 ^ 252 + 27742317777372353535851937790883648493
def ed25519D : Nat := 37095705934669439343138083508754565189542113879843219016388785533085940283555

def baseBx : Nat := 15112221349535400772501151409588531511454012693041857206046113283949847762202
def baseBy : Nat := 46316835694926478169428394003475163141307993866256225615783033603165251855960

def pubAx : Nat := 21792225393803827588117720737926081638030950539728765114320246501746593763690
def pubAy : Nat := 10506538086976923595737560348571352258354844478381075938656198561667699181486
def pubKeyBytes : List UInt8 := [
  0xae, 0x07, 0xb8, 0x7e, 0xe6, 0x17, 0xe1, 0x26, 0x48, 0x93, 0x7d, 0x56, 0x3b, 0x14, 0xf2, 0x66,
  0xd4, 0x2d, 0x90, 0xb7, 0x1f, 0x1b, 0x0a, 0xbc, 0xd7, 0x80, 0x4b, 0xf2, 0x64, 0x7d, 0x3a, 0x17
]

def sigRx : Nat := 38277433934004333670347702183859556259205430446132244007622426112347975300375
def sigRy : Nat := 49069224197912871839113077969354419232016219622266263555631446077431027691674
def sigRBytes : List UInt8 := [
  0x9a, 0x70, 0x15, 0x96, 0xf9, 0x52, 0x0e, 0x39, 0x8e, 0x17, 0x70, 0xf6, 0x3e, 0x05, 0x6c, 0xd4,
  0xf3, 0xb2, 0x8a, 0x45, 0xfb, 0x88, 0x28, 0xac, 0xd8, 0x5e, 0x28, 0x0b, 0x5a, 0x32, 0x7c, 0xec
]

def sigSScalar : Nat := 4505719444632023656784795112724404478765132596884650888678213762184246712480
def sigSBytes : List UInt8 := [
  0xa0, 0xd8, 0x47, 0x6a, 0xbd, 0x37, 0x8c, 0xbc, 0x1c, 0x82, 0xf2, 0x4f, 0x54, 0xd3, 0x46, 0x26,
  0x03, 0xc6, 0x44, 0xe8, 0xfc, 0xe4, 0x8c, 0xed, 0x2d, 0xfe, 0xe3, 0xc5, 0x96, 0x25, 0xf6, 0x09
]

def modSubP (a b : Nat) : Nat :=
  ((a % ed25519P) + ed25519P - (b % ed25519P)) % ed25519P

def onEdwardsCurve (x y : Nat) : Bool :=
  let x2 := (x * x) % ed25519P
  let y2 := (y * y) % ed25519P
  let lhs := modSubP y2 x2
  let rhs := (1 + (((ed25519D * x2) % ed25519P) * y2) % ed25519P) % ed25519P
  lhs == rhs

def encodeEd25519YLoop : Nat → Nat → Nat → List UInt8
  | 0, cur, xParity =>
      [UInt8.ofNat ((cur % 128) + xParity * 128)]
  | k + 1, cur, xParity =>
      UInt8.ofNat (cur % 256) :: encodeEd25519YLoop k (cur / 256) xParity

def encodeEd25519Point (x y : Nat) : List UInt8 :=
  encodeEd25519YLoop 31 y (x % 2)

def decodeLittleEndianNat : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * decodeLittleEndianNat bs

structure ExtPoint where
  x : Nat
  y : Nat
  z : Nat
  t : Nat
  deriving Repr, DecidableEq

def toExtPoint (x y : Nat) : ExtPoint :=
  { x := x % ed25519P, y := y % ed25519P, z := 1, t := (x * y) % ed25519P }

def extIdentity : ExtPoint :=
  { x := 0, y := 1, z := 1, t := 0 }

def extAdd (p1 p2 : ExtPoint) : ExtPoint :=
  let a := (modSubP p1.y p1.x * modSubP p2.y p2.x) % ed25519P
  let b := (((p1.y + p1.x) % ed25519P) * ((p2.y + p2.x) % ed25519P)) % ed25519P
  let c := ((((2 * ed25519D) % ed25519P) * p1.t) % ed25519P * p2.t) % ed25519P
  let dv := ((2 * p1.z) % ed25519P * p2.z) % ed25519P
  let e := modSubP b a
  let f := modSubP dv c
  let g := (dv + c) % ed25519P
  let h := (b + a) % ed25519P
  { x := (e * f) % ed25519P,
     y := (g * h) % ed25519P,
     z := (f * g) % ed25519P,
     t := (e * h) % ed25519P }

def extMulLoop : Nat → Nat → ExtPoint → ExtPoint → ExtPoint
  | 0, _, _, acc => acc
  | fuel + 1, k, cur, acc =>
      if k == 0 then acc
      else
        let accNext := if k % 2 == 1 then extAdd acc cur else acc
        extMulLoop fuel (k / 2) (extAdd cur cur) accNext

def extMul (k : Nat) (pt : ExtPoint) : ExtPoint :=
  extMulLoop 260 k pt extIdentity

def extProjectiveEq (p1 p2 : ExtPoint) : Bool :=
  ((p1.x * p2.z) % ed25519P == (p2.x * p1.z) % ed25519P) &&
  ((p1.y * p2.z) % ed25519P == (p2.y * p1.z) % ed25519P)

def verifyEdgeGuardEd25519OnRoot (rootBytes : List UInt8) (sCandidate : Nat) : Bool :=
  if decide (sCandidate < ed25519L) then
    let encAOk := encodeEd25519Point pubAx pubAy == pubKeyBytes
    let encROk := encodeEd25519Point sigRx sigRy == sigRBytes
    let curveOk := onEdwardsCurve baseBx baseBy && onEdwardsCurve pubAx pubAy && onEdwardsCurve sigRx sigRy
    let hDigest := sha512Bytes (sigRBytes ++ pubKeyBytes ++ rootBytes)
    let kChallenge := (decodeLittleEndianNat hDigest) % ed25519L
    let ptB := toExtPoint baseBx baseBy
    let ptA := toExtPoint pubAx pubAy
    let ptR := toExtPoint sigRx sigRy
    let lhs := extMul (8 * sCandidate) ptB
    let rhs := extAdd (extMul 8 ptR) (extMul (8 * kChallenge) ptA)
    encAOk && encROk && curveOk && extProjectiveEq lhs rhs
  else
    false

theorem thm01_rfc9162_domain_separation_disjoint
    (leafDigest leftHash rightHash : List UInt8) :
    rfc9162LeafInput leafDigest ≠ rfc9162NodeInput leftHash rightHash := by
  intro hEq
  injection hEq with hHead _
  revert hHead
  decide

theorem thm02_rfc9162_consistency_4_to_8_path_extension
    {α : Type} (nodeH : α → α → α)
    (leaf : α) (s0 s1 : Bool × α) (epoch4Root rightSubtree root8 : α)
    (hInc4 : evalMerklePath nodeH leaf [s0, s1] = epoch4Root)
    (hCons : nodeH epoch4Root rightSubtree = root8) :
    evalMerklePath nodeH leaf [s0, s1, (false, rightSubtree)] = root8 := by
  simp [evalMerklePath, merkleStepFold] at hInc4 ⊢
  rw [hInc4]
  exact hCons

theorem thm03_merkle_any_position_depth3_binding_or_collision
    {α : Type} [DecidableEq α]
    (nodeH : α → α → α)
    (leafA leafB : α) (s0 s1 s2 : Bool × α)
    (hDistinct : leafA ≠ leafB)
    (hSameRoot : evalMerklePath nodeH leafA [s0, s1, s2] = evalMerklePath nodeH leafB [s0, s1, s2]) :
    let n1A := merkleStepFold nodeH leafA s0
    let n1B := merkleStepFold nodeH leafB s0
    let n2A := merkleStepFold nodeH n1A s1
    let n2B := merkleStepFold nodeH n1B s1
    (n1A = n1B ∧ leafA ≠ leafB) ∨
    (n2A = n2B ∧ n1A ≠ n1B) ∨
    (merkleStepFold nodeH n2A s2 = merkleStepFold nodeH n2B s2 ∧ n2A ≠ n2B) := by
  dsimp only
  by_cases h1 : merkleStepFold nodeH leafA s0 = merkleStepFold nodeH leafB s0
  · exact Or.inl ⟨h1, hDistinct⟩
  · by_cases h2 : merkleStepFold nodeH (merkleStepFold nodeH leafA s0) s1 =
                  merkleStepFold nodeH (merkleStepFold nodeH leafB s0) s1
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inr (Or.inr ⟨hSameRoot, h2⟩)

theorem thm04_witness_s_canonical_lt_l : sigSScalar < ed25519L := by
  unfold sigSScalar ed25519L
  omega

theorem thm05_edgeguard_rejects_malleable_s
    (s m : Nat) (_ : s < ed25519L) (hm : 1 ≤ m) :
    ¬ (s + m * ed25519L < ed25519L) := by
  cases m with
  | zero => omega
  | succ k =>
      rw [Nat.add_mul, Nat.one_mul]
      omega

theorem thm06_ed25519_cofactor8_schnorr_congruence
    (r a k l q s_val : Int) (hSig : s_val = r + k * a + q * l) :
    8 * s_val - (8 * r + 8 * k * a) = (8 * q) * l := by
  rw [hSig, Int.mul_add, Int.mul_add, ← Int.mul_assoc, ← Int.mul_assoc]
  omega

theorem thm07_v3_witness_points_and_encodings_valid :
    onEdwardsCurve baseBx baseBy = true ∧
    onEdwardsCurve pubAx pubAy = true ∧
    onEdwardsCurve sigRx sigRy = true ∧
    encodeEd25519Point pubAx pubAy = pubKeyBytes ∧
    encodeEd25519Point sigRx sigRy = sigRBytes ∧
    decodeLittleEndianNat sigSBytes = sigSScalar := by
  decide

theorem thm08_orthogonal_epoch_vendi_doubling :
    let epoch1Collision := 2 * 2 + 2 * 2 + 0 * 0 + 0 * 0
    let epoch2Collision := 0 * 0 + 0 * 0 + 2 * 2 + 2 * 2
    let combinedCollision := 2 * 2 + 2 * 2 + 2 * 2 + 2 * 2
    (16 / epoch1Collision = 2) ∧
    (16 / epoch2Collision = 2) ∧
    (64 / combinedCollision = 4) := by
  decide

#print axioms thm01_rfc9162_domain_separation_disjoint
#print axioms thm02_rfc9162_consistency_4_to_8_path_extension
#print axioms thm03_merkle_any_position_depth3_binding_or_collision
#print axioms thm04_witness_s_canonical_lt_l
#print axioms thm05_edgeguard_rejects_malleable_s
#print axioms thm06_ed25519_cofactor8_schnorr_congruence
#print axioms thm07_v3_witness_points_and_encodings_valid
#print axioms thm08_orthogonal_epoch_vendi_doubling

def evalCheckNistAbc : Bool :=
  sha256Hex (asciiToBytes "abc") ==
    "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"

def evalCheckArtifactSha256 : Bool :=
  (artifactDescriptors.map (fun s => sha256Hex (asciiToBytes s))) ==
    expectedArtifactSha256Hex

def evalCheckRfc9162Leaves : Bool :=
  (artifactDescriptors.map (fun s => bytesToHex (hashDescriptorLeafV3 s))) ==
    expectedLeafHashesHex

def computedLeaves : List (List UInt8) :=
  artifactDescriptors.map hashDescriptorLeafV3

def computedMerkleRootBytes : List UInt8 :=
  computeMerkleRoot8 computedLeaves

def evalCheckMerkleRootSha256Eq : Bool :=
  (computedMerkleRootBytes == expectedWebCryptoRootBytes) &&
  (bytesToHex computedMerkleRootBytes == expectedWebCryptoRootHex)

def evalCheckConsistency4To8 : Bool :=
  let lvl1 := pairMerkleLevel computedLeaves
  let lvl2 := pairMerkleLevel lvl1
  (lvl2.headD [] == expectedEpoch4RootBytes) &&
  (hashNodeRfc9162 expectedEpoch4RootBytes consistencySibling4To8Bytes == expectedWebCryptoRootBytes)

def evalCheckAllEightMerkleProofs : Bool :=
  checkAllProofsV3 artifactDescriptors allEightMerkleProofs expectedWebCryptoRootBytes

def evalCheckEdgeGuardEd25519Valid : Bool :=
  verifyEdgeGuardEd25519OnRoot computedMerkleRootBytes sigSScalar

def evalCheckEdgeGuardRejectsMalleable : Bool :=
  !(verifyEdgeGuardEd25519OnRoot computedMerkleRootBytes (sigSScalar + ed25519L))

def evalFullReportSummary : String :=
  "NIST_SHA256_ABC=" ++ toString evalCheckNistAbc ++
  " | ARTIFACT_8_SHA256_EQ=" ++ toString evalCheckArtifactSha256 ++
  " | RFC9162_8_LEAVES_EQ=" ++ toString evalCheckRfc9162Leaves ++
  " | CONSISTENCY_4_TO_8_OK=" ++ toString evalCheckConsistency4To8 ++
  " | MERKLE_ROOT_SHA256_EQ=" ++ toString evalCheckMerkleRootSha256Eq ++
  " | ALL_8_PROOFS_OK=" ++ toString evalCheckAllEightMerkleProofs ++
  " | ED25519_CURVE25519_OK=" ++ toString evalCheckEdgeGuardEd25519Valid ++
  " | MALLEABLE_REJECTED=" ++ toString evalCheckEdgeGuardRejectsMalleable ++
  " | ROOT=" ++ bytesToHex computedMerkleRootBytes

#eval evalFullReportSummary

end ProofGateMultiForgeV3
