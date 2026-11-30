-- SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
-- SPDX-License-Identifier: MIT
--
-- ProofGateKonu5ZenodoDoiChronoLawSoundness.lean
-- Package: HIBRIT-KESIF-202611300636-9D784B | Topic: KONU-5-FIRSAT-KOTA-RADARI
-- Work Item: IS-K5-ZENODO-ED25519-CHRONO-OMEGA-LAW-9D784B
-- Pure-Init Core Lean 4 (--trust=0, -DwarningAsError=true, zero ASCII-36, zero sorryAx)

set_option autoImplicit false
set_option warningAsError true

namespace ProofGateKonu5ZenodoChronoLaw

def zenodoPrefixChars : List Char := "10.5281/zenodo.".toList

def isAsciiDigit (c : Char) : Bool :=
  decide (48 ≤ c.toNat) && decide (c.toNat ≤ 57)

def isNonZeroAsciiDigit (c : Char) : Bool :=
  decide (49 ≤ c.toNat) && decide (c.toNat ≤ 57)

def parseDigitsLoop : List Char → Nat → Option Nat
  | [], acc => some acc
  | c :: cs, acc =>
      if isAsciiDigit c then
        parseDigitsLoop cs (acc * 10 + (c.toNat - 48))
      else
        none

def dropMatchingPrefix : List Char → List Char → Option (List Char)
  | [], rest => some rest
  | p :: ps, c :: cs =>
      if decide (p.toNat = c.toNat) then dropMatchingPrefix ps cs else none
  | _ :: _, [] => none

def parseZenodoDoi (s : String) : Option Nat :=
  match dropMatchingPrefix zenodoPrefixChars s.toList with
  | none => none
  | some [] => none
  | some (d0 :: ds) =>
      if isNonZeroAsciiDigit d0 then
        parseDigitsLoop ds (d0.toNat - 48)
      else
        none

def isLeapYear (y : Nat) : Bool :=
  (decide (y % 4 = 0) && !decide (y % 100 = 0)) || decide (y % 400 = 0)

def daysInMonth (y m : Nat) : Nat :=
  match m with
  | 1 => 31
  | 2 => if isLeapYear y then 29 else 28
  | 3 => 31
  | 4 => 30
  | 5 => 31
  | 6 => 30
  | 7 => 31
  | 8 => 31
  | 9 => 30
  | 10 => 31
  | 11 => 30
  | 12 => 31
  | _ => 0

def validGregorian (y m d : Nat) : Bool :=
  decide (1 ≤ y) && decide (1 ≤ m) && decide (m ≤ 12) &&
  decide (1 ≤ d) && decide (d ≤ daysInMonth y m)

def monthLengthsNonLeap : List Nat :=
  [31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]

def gregorianCumDaysNonLeap : List Nat :=
  [0, 31, 59, 90, 120, 151, 181, 212, 243, 273, 304, 334]

def sumPriorMonths : Nat → Nat → Nat
  | _, 0 => 0
  | _, 1 => 0
  | y, m + 1 => sumPriorMonths y m + daysInMonth y m

def dayOfYear (y m d : Nat) : Nat :=
  sumPriorMonths y m + d

def civilToDays (y m d : Int) : Int :=
  let yAdj := if m ≤ 2 then y - 1 else y
  let era := if yAdj ≥ 0 then yAdj / 400 else (yAdj - 399) / 400
  let yoe := yAdj - era * 400
  let mp := if m > 2 then m - 3 else m + 9
  let doy := (153 * mp + 2) / 5 + d - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

structure BitemporalZenodoRecord where
  recordId : Nat
  validYear : Nat
  validMonth : Nat
  validDay : Nat
  txYear : Nat
  txMonth : Nat
  txDay : Nat
  deriving Repr, DecidableEq

def rec20932892 : BitemporalZenodoRecord :=
  { recordId := 20932892,
    validYear := 2026, validMonth := 6, validDay := 26,
    txYear := 2026, txMonth := 11, txDay := 20 }

def rec22599367 : BitemporalZenodoRecord :=
  { recordId := 22599367,
    validYear := 2026, validMonth := 9, validDay := 7,
    txYear := 2026, txMonth := 9, txDay := 7 }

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

def rfc9162LeafInput (payload : List UInt8) : List UInt8 :=
  (0x00 : UInt8) :: payload

def rfc9162NodeInput (leftHash rightHash : List UInt8) : List UInt8 :=
  (0x01 : UInt8) :: (leftHash ++ rightHash)

def hashLeafRfc9162 (payload : List UInt8) : List UInt8 :=
  sha256Bytes (rfc9162LeafInput payload)

def hashNodeRfc9162 (leftHash rightHash : List UInt8) : List UInt8 :=
  sha256Bytes (rfc9162NodeInput leftHash rightHash)

def ed25519P : Nat := 2 ^ 255 - 19
def ed25519L : Nat := 2 ^ 252 + 27742317777372353535851937790883648493
def ed25519D : Nat := 37095705934669439343138083508754565189542113879843219016388785533085940283555

def baseBx : Nat := 15112221349535400772501151409588531511454012693041857206046113283949847762202
def baseBy : Nat := 46316835694926478169428394003475163141307993866256225615783033603165251855960

def pubAx : Nat := 30543800596634904227847223714154925588966035462563515593512119793433297637019
def pubAy : Nat := 54393175561768786413628155669908595684487639876784516195805565459864496366700
def pubKeyBytes : List UInt8 :=
  [0x6c, 0xe4, 0x5f, 0x2b, 0xde, 0x11, 0x65, 0x43, 0x3f, 0xeb, 0x4b, 0x71, 0x35, 0x88, 0xc0, 0x14,
   0x4d, 0xc3, 0xc7, 0xfd, 0x6e, 0xec, 0x22, 0x95, 0xb4, 0x24, 0xc8, 0x7d, 0x45, 0x72, 0x41, 0xf8]

def jcs20932892 : String :=
  "{\"concept_doi\":\"10.5281/zenodo.20932891\",\"created_utc\":\"2026-11-20T12:55:31Z\",\"doi\":\"10.5281/zenodo.20932892\",\"files_bytes\":697646414,\"grants\":[\"EP/Y031059/1\",\"URF\\\\R1\\\\231631\",\"I000325N\",\"I000521N\"],\"md5\":\"af9d88fe2939e34dd3075b4818dc2e4e\",\"publication_date\":\"2026-06-26\",\"resource_type\":\"dataset\",\"spdx_license\":\"CC-BY-4.0\"}"

def sig1Rx : Nat := 53371152065150561013337919782833772645477008390844797939381669777856816991747
def sig1Ry : Nat := 57252755450435782113196937572219017117980348649105085670138551433790591316005
def sig1RBytes : List UInt8 :=
  [0x25, 0xb0, 0xff, 0x24, 0xe7, 0x60, 0x5c, 0xbb, 0x42, 0xc3, 0xb3, 0x96, 0x48, 0x9c, 0x5d, 0xd1,
   0x88, 0x8e, 0x7e, 0x17, 0xec, 0xd7, 0x0e, 0x82, 0x65, 0x12, 0x08, 0x9b, 0x46, 0xe9, 0x93, 0xfe]
def sig1S : Nat := 3932788886901375328924861149766028692011784149721107889885773886605033279689

def jcs22599367 : String :=
  "{\"concept_doi\":\"10.5281/zenodo.22599366\",\"created_utc\":\"2026-09-07T14:31:10Z\",\"doi\":\"10.5281/zenodo.22599367\",\"fellowship\":\"IRS-Fellowship-RSECon25\",\"files_bytes\":5798854,\"md5\":[\"e1f6f273154808347ea32d5d166d9801\",\"0293d08cc2c9bf42b92ccfb1a0cbc340\"],\"publication_date\":\"2026-09-07\",\"resource_type\":\"presentation\",\"spdx_license\":\"CC-BY-4.0\"}"

def sig2Rx : Nat := 26756545352277155209296820258962502627881864802128550856575955233867506107949
def sig2Ry : Nat := 32147778115355908467328648287858720904363617711306275836463207269184062956484
def sig2RBytes : List UInt8 :=
  [0xc4, 0x23, 0x51, 0x4c, 0xc3, 0x63, 0x1b, 0x20, 0xe6, 0xa9, 0x06, 0x3a, 0x9e, 0x58, 0xd8, 0xdf,
   0x00, 0xf7, 0x1d, 0xab, 0xc7, 0xb2, 0xc9, 0xd0, 0xeb, 0x2b, 0x04, 0x2a, 0x63, 0xff, 0x12, 0xc7]
def sig2S : Nat := 2090816713492022141930875176724149300940024831424409329164701829367280906483

def expectedMerkleRootBytes : List UInt8 :=
  [0x0a, 0x2b, 0x47, 0x8e, 0x84, 0xc9, 0xa2, 0x6e, 0xba, 0xef, 0x3e, 0xca, 0x42, 0xc9, 0x06, 0xad,
   0x86, 0xd0, 0x31, 0xac, 0xde, 0x15, 0xe3, 0x82, 0x0e, 0x20, 0x86, 0x3f, 0x10, 0x84, 0xb4, 0x2b]
def expectedMerkleRootHex : String :=
  "0a2b478e84c9a26ebaef3eca42c906ad86d031acde15e3820e20863f1084b42b"

def sigRootRx : Nat := 50205835589628875553863890667256055984575007894405467184180110603611670921740
def sigRootRy : Nat := 2659094677721718751085671033718581703208142433624168663550481095231575565314
def sigRootRBytes : List UInt8 :=
  [0x02, 0x24, 0x6a, 0x06, 0xa7, 0xb6, 0xce, 0x2c, 0xc7, 0x1d, 0x44, 0x92, 0x43, 0xc7, 0x21, 0xce,
   0x42, 0x46, 0xe5, 0x78, 0x2a, 0x17, 0x8b, 0xa0, 0x77, 0x26, 0xb2, 0x56, 0x87, 0xfe, 0xe0, 0x05]
def sigRootS : Nat := 6736115362524536240341123541753819880849856728635405553726902456209952960979

def modSubP (a b : Nat) : Nat :=
  ((a % ed25519P) + ed25519P - (b % ed25519P)) % ed25519P

def onEdwardsCurve (x y : Nat) : Bool :=
  let x2 := (x * x) % ed25519P
  let y2 := (y * y) % ed25519P
  let lhs := modSubP y2 x2
  let rhs := (1 + (((ed25519D * x2) % ed25519P) * y2) % ed25519P) % ed25519P
  decide (lhs = rhs)

def encodeEd25519Point (x y : Nat) : List UInt8 :=
  Id.run do
    let mut out : List UInt8 := []
    let mut cur := y
    for _ in [0:31] do
      out := out ++ [UInt8.ofNat (cur % 256)]
      cur := cur / 256
    let lastByte := (UInt8.ofNat (cur % 128)) ||| (UInt8.ofNat ((x % 2) * 128))
    return out ++ [lastByte]

def decodeLittleEndianNat (bs : List UInt8) : Nat :=
  bs.foldr (fun b acc => acc * 256 + b.toNat) 0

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
      if decide (k = 0) then acc
      else
        let accNext := if decide (k % 2 = 1) then extAdd acc cur else acc
        extMulLoop fuel (k / 2) (extAdd cur cur) accNext

def extMul (k : Nat) (pt : ExtPoint) : ExtPoint :=
  extMulLoop 260 k pt extIdentity

def extProjectiveEq (p1 p2 : ExtPoint) : Bool :=
  decide ((p1.x * p2.z) % ed25519P = (p2.x * p1.z) % ed25519P) &&
  decide ((p1.y * p2.z) % ed25519P = (p2.y * p1.z) % ed25519P)

def verifyEd25519Msg (msgBytes sigRBytesIn : List UInt8) (rx ry sCandidate : Nat) : Bool :=
  if decide (sCandidate < ed25519L) then
    let encAOk := decide (encodeEd25519Point pubAx pubAy = pubKeyBytes)
    let encROk := decide (encodeEd25519Point rx ry = sigRBytesIn)
    let curveOk := onEdwardsCurve baseBx baseBy && onEdwardsCurve pubAx pubAy && onEdwardsCurve rx ry
    let hDigest := sha512Bytes (sigRBytesIn ++ pubKeyBytes ++ msgBytes)
    let kChallenge := (decodeLittleEndianNat hDigest) % ed25519L
    let ptB := toExtPoint baseBx baseBy
    let ptA := toExtPoint pubAx pubAy
    let ptR := toExtPoint rx ry
    let lhs := extMul (8 * sCandidate) ptB
    let rhs := extAdd (extMul 8 ptR) (extMul (8 * kChallenge) ptA)
    encAOk && encROk && curveOk && extProjectiveEq lhs rhs
  else
    false

def openalexProbe1Cms : Nat := 184235
def openalexProbe2Cms : Nat := 161124
def gatewayTimeout404Cms : Nat := 540041
def zenodoFallback1Cms : Nat := 291527
def zenodoFallback2Cms : Nat := 72444
def chronoTargetTotalCms : Nat := 1249371

structure FallbackEvent where
  httpStatus : Nat
  timedOut : Bool
  ed25519Verified : Bool
  merkleVerified : Bool
  cashOutflowCents : Nat
  deriving Repr, DecidableEq

def fallbackAdmit (ev : FallbackEvent) : Bool :=
  (decide (ev.httpStatus = 200) || decide (ev.httpStatus = 429) || ev.timedOut) &&
  ev.ed25519Verified && ev.merkleVerified && decide (ev.cashOutflowCents = 0)

def lock80Cap (quotaCap : Nat) : Nat :=
  (quotaCap * 80) / 100

def stellarVarSeq : List Nat := [1, 2, 2, 3, 5, 7, 14, 29]
def oeisA337745Tail8 : List Nat := [1, 2, 2, 3, 5, 7, 14, 20]

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def isNonDecreasing : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a ≤ b) && isNonDecreasing (b :: rest)

def prefixSumsAux : List Nat → Nat → List Nat
  | [], _ => []
  | x :: xs, acc => acc :: prefixSumsAux xs (acc + x)

def prefixSumsZero (xs : List Nat) : List Nat :=
  prefixSumsAux xs 0

inductive SpdxLicense where
  | CC0_1_0
  | MIT
  | BSD_3_Clause
  | Apache_2_0
  | CC_BY_4_0
  | MPL_2_0
  | LGPL_3_0_Only
  | GPL_2_0_Only
  | GPL_3_0_Only
  | AGPL_3_0_Only
  | Unlicensed
  deriving Repr, DecidableEq

inductive LinkMode where
  | DataOrMedia
  | DynamicLibrary
  | StaticCode
  deriving Repr, DecidableEq

def copyleftRank : SpdxLicense → Nat
  | .CC0_1_0       => 0
  | .MIT           => 1
  | .BSD_3_Clause  => 1
  | .Apache_2_0    => 2
  | .CC_BY_4_0     => 2
  | .MPL_2_0       => 3
  | .LGPL_3_0_Only => 4
  | .GPL_2_0_Only  => 5
  | .GPL_3_0_Only  => 6
  | .AGPL_3_0_Only => 7
  | .Unlicensed    => 8

def joinSpdx (a b : SpdxLicense) : SpdxLicense :=
  if decide (copyleftRank a ≤ copyleftRank b) then b else a

def spdxCompatible (inbound outbound : SpdxLicense) (mode : LinkMode) : Bool :=
  match inbound with
  | .Unlicensed => false
  | .CC0_1_0 | .MIT | .BSD_3_Clause =>
      match outbound with
      | .CC0_1_0 | .Unlicensed => false
      | _ => true
  | .Apache_2_0 =>
      match outbound with
      | .Apache_2_0 | .GPL_3_0_Only | .AGPL_3_0_Only => true
      | _ => false
  | .CC_BY_4_0 =>
      match mode with
      | .DataOrMedia =>
          match outbound with
          | .CC0_1_0 | .Unlicensed => false
          | _ => true
      | .DynamicLibrary | .StaticCode => false
  | .MPL_2_0 =>
      match outbound with
      | .MPL_2_0 | .GPL_3_0_Only | .AGPL_3_0_Only => true
      | .MIT | .BSD_3_Clause | .Apache_2_0 =>
          match mode with
          | .DynamicLibrary | .DataOrMedia => true
          | .StaticCode => false
      | _ => false
  | .LGPL_3_0_Only =>
      match outbound with
      | .LGPL_3_0_Only | .GPL_3_0_Only | .AGPL_3_0_Only => true
      | .MIT | .BSD_3_Clause | .Apache_2_0 | .MPL_2_0 =>
          match mode with
          | .DynamicLibrary | .DataOrMedia => true
          | .StaticCode => false
      | _ => false
  | .GPL_2_0_Only =>
      decide (outbound = .GPL_2_0_Only)
  | .GPL_3_0_Only =>
      decide (outbound = .GPL_3_0_Only) || decide (outbound = .AGPL_3_0_Only)
  | .AGPL_3_0_Only =>
      decide (outbound = .AGPL_3_0_Only)

theorem thm01_zenodo_doi_20932892_valid :
    parseZenodoDoi "10.5281/zenodo.20932892" = some 20932892 := by
  decide

theorem thm02_zenodo_doi_22599367_valid :
    parseZenodoDoi "10.5281/zenodo.22599367" = some 22599367 := by
  decide

theorem thm03_zenodo_doi_rejects_malformed :
    parseZenodoDoi "10.1000/zenodo.20932892" = none ∧
    parseZenodoDoi "10.5281/zenodo." = none ∧
    parseZenodoDoi "10.5281/zenodo.020932892" = none ∧
    parseZenodoDoi "10.5281/zenodo.2093289a" = none := by
  decide

theorem thm04_zenodo_record_id_strict_order :
    rec20932892.recordId < rec22599367.recordId ∧
    rec22599367.recordId - rec20932892.recordId = 1666475 := by
  decide

theorem thm05_year_2026_non_leap_and_dates_valid :
    isLeapYear 2026 = false ∧
    validGregorian 2026 6 26 = true ∧
    validGregorian 2026 9 7 = true ∧
    validGregorian 2026 11 20 = true := by
  decide

theorem thm06_gregorian_rejects_phantom_dates :
    validGregorian 2026 2 29 = false ∧
    validGregorian 2026 6 31 = false ∧
    validGregorian 2026 9 31 = false ∧
    validGregorian 2026 13 1 = false := by
  decide

theorem thm07_exact_73_day_valid_time_gap :
    dayOfYear 2026 6 26 = 177 ∧
    dayOfYear 2026 9 7 = 250 ∧
    dayOfYear 2026 9 7 - dayOfYear 2026 6 26 = 73 := by
  decide

theorem thm08_bitemporal_valid_vs_tx_inversion :
    dayOfYear rec20932892.validYear rec20932892.validMonth rec20932892.validDay <
      dayOfYear rec22599367.validYear rec22599367.validMonth rec22599367.validDay ∧
    dayOfYear rec22599367.txYear rec22599367.txMonth rec22599367.txDay <
      dayOfYear rec20932892.txYear rec20932892.txMonth rec20932892.txDay ∧
    dayOfYear 2026 11 20 - dayOfYear 2026 9 7 = 74 ∧
    dayOfYear 2026 11 20 - dayOfYear 2026 6 26 = 147 := by
  decide

theorem thm09_hinnant_civil_days_gap_consistent :
    civilToDays 2026 9 7 - civilToDays 2026 6 26 = 73 ∧
    civilToDays 2026 11 20 - civilToDays 2026 6 26 = 147 := by
  decide

theorem thm10_ed25519_witness_points_on_curve :
    onEdwardsCurve baseBx baseBy = true ∧
    onEdwardsCurve pubAx pubAy = true ∧
    onEdwardsCurve sig1Rx sig1Ry = true ∧
    onEdwardsCurve sig2Rx sig2Ry = true ∧
    onEdwardsCurve sigRootRx sigRootRy = true := by
  decide

theorem thm11_ed25519_scalars_canonical_lt_l :
    sig1S < ed25519L ∧ sig2S < ed25519L ∧ sigRootS < ed25519L := by
  unfold sig1S sig2S sigRootS ed25519L
  omega

theorem thm12_ed25519_rejects_malleable_scalar
    (s m : Nat) (_ : s < ed25519L) (hm : 1 ≤ m) :
    ¬ (s + m * ed25519L < ed25519L) := by
  cases m with
  | zero => omega
  | succ k =>
      rw [Nat.add_mul, Nat.one_mul]
      omega

theorem thm13_rfc9162_leaf_node_domain_disjoint
    (leaf leftH rightH : List UInt8) :
    rfc9162LeafInput leaf ≠ rfc9162NodeInput leftH rightH := by
  intro hEq
  injection hEq with hHead _
  revert hHead
  decide

theorem thm14_chrono_hypermem_12493_71ms_decomposition :
    openalexProbe1Cms + openalexProbe2Cms + gatewayTimeout404Cms +
      zenodoFallback1Cms + zenodoFallback2Cms = chronoTargetTotalCms ∧
    zenodoFallback1Cms + zenodoFallback2Cms = 363971 ∧
    openalexProbe1Cms + openalexProbe2Cms + gatewayTimeout404Cms = 885400 := by
  decide

theorem thm15_fallback_preserves_integrity_under_429_or_timeout
    (ev : FallbackEvent) :
    (ev.httpStatus = 429 → ev.ed25519Verified = true → ev.merkleVerified = true →
      ev.cashOutflowCents = 0 → fallbackAdmit ev = true) ∧
    (ev.timedOut = true → ev.ed25519Verified = true → ev.merkleVerified = true →
      ev.cashOutflowCents = 0 → fallbackAdmit ev = true) ∧
    (ev.ed25519Verified = false → fallbackAdmit ev = false) ∧
    (ev.cashOutflowCents > 0 → fallbackAdmit ev = false) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h429 hEd hMk hCash
    simp [fallbackAdmit, h429, hEd, hMk, hCash]
  · intro hTo hEd hMk hCash
    simp [fallbackAdmit, hTo, hEd, hMk, hCash]
  · intro hNoEd
    simp [fallbackAdmit, hNoEd]
  · intro hPos
    have hNe : ev.cashOutflowCents ≠ 0 := Nat.ne_of_gt hPos
    simp [fallbackAdmit, hNe]

theorem thm16_lock80_quota_ceiling_and_monotone
    (a b : Nat) (h : a ≤ b) :
    lock80Cap a ≤ lock80Cap b ∧ lock80Cap b ≤ b := by
  unfold lock80Cap
  omega

theorem thm17_omega_lean_zenodo20932892_oeis_a337745_split :
    isNonDecreasing stellarVarSeq = true ∧
    listSum stellarVarSeq = 63 ∧
    stellarVarSeq.take 7 = oeisA337745Tail8.take 7 ∧
    stellarVarSeq ≠ oeisA337745Tail8 ∧
    prefixSumsZero monthLengthsNonLeap = gregorianCumDaysNonLeap := by
  decide

theorem thm18_law_as_math_apache2_gpl2_vs_gpl3_asymmetry :
    spdxCompatible .Apache_2_0 .GPL_2_0_Only .StaticCode = false ∧
    spdxCompatible .Apache_2_0 .GPL_3_0_Only .StaticCode = true := by
  decide

theorem thm19_law_as_math_cc_by_4_0_zenodo_pipeline_admissible :
    spdxCompatible .CC_BY_4_0 .MIT .DataOrMedia = true ∧
    spdxCompatible .CC_BY_4_0 .Apache_2_0 .DataOrMedia = true ∧
    spdxCompatible .MIT .Apache_2_0 .StaticCode = true ∧
    spdxCompatible .BSD_3_Clause .Apache_2_0 .StaticCode = true ∧
    spdxCompatible .CC_BY_4_0 .GPL_2_0_Only .StaticCode = false ∧
    spdxCompatible .Unlicensed .MIT .DataOrMedia = false := by
  decide

theorem thm20_law_as_math_copyleft_rank_monotone
    (a b : SpdxLicense) :
    copyleftRank a ≤ copyleftRank (joinSpdx a b) ∧
    copyleftRank b ≤ copyleftRank (joinSpdx a b) := by
  unfold joinSpdx
  by_cases h : copyleftRank a ≤ copyleftRank b
  · simp [h]
  · simp [h]
    omega

#print axioms thm01_zenodo_doi_20932892_valid
#print axioms thm02_zenodo_doi_22599367_valid
#print axioms thm03_zenodo_doi_rejects_malformed
#print axioms thm04_zenodo_record_id_strict_order
#print axioms thm05_year_2026_non_leap_and_dates_valid
#print axioms thm06_gregorian_rejects_phantom_dates
#print axioms thm07_exact_73_day_valid_time_gap
#print axioms thm08_bitemporal_valid_vs_tx_inversion
#print axioms thm09_hinnant_civil_days_gap_consistent
#print axioms thm10_ed25519_witness_points_on_curve
#print axioms thm11_ed25519_scalars_canonical_lt_l
#print axioms thm12_ed25519_rejects_malleable_scalar
#print axioms thm13_rfc9162_leaf_node_domain_disjoint
#print axioms thm14_chrono_hypermem_12493_71ms_decomposition
#print axioms thm15_fallback_preserves_integrity_under_429_or_timeout
#print axioms thm16_lock80_quota_ceiling_and_monotone
#print axioms thm17_omega_lean_zenodo20932892_oeis_a337745_split
#print axioms thm18_law_as_math_apache2_gpl2_vs_gpl3_asymmetry
#print axioms thm19_law_as_math_cc_by_4_0_zenodo_pipeline_admissible
#print axioms thm20_law_as_math_copyleft_rank_monotone

def computedLeaf1 : List UInt8 := hashLeafRfc9162 (asciiToBytes jcs20932892)
def computedLeaf2 : List UInt8 := hashLeafRfc9162 (asciiToBytes jcs22599367)
def computedMerkleRoot : List UInt8 := hashNodeRfc9162 computedLeaf1 computedLeaf2

def evalSig1Ok : Bool :=
  verifyEd25519Msg (asciiToBytes jcs20932892) sig1RBytes sig1Rx sig1Ry sig1S

def evalSig2Ok : Bool :=
  verifyEd25519Msg (asciiToBytes jcs22599367) sig2RBytes sig2Rx sig2Ry sig2S

def evalMerkleRootOk : Bool :=
  decide (computedMerkleRoot = expectedMerkleRootBytes) &&
  decide (bytesToHex computedMerkleRoot = expectedMerkleRootHex)

def evalSigRootOk : Bool :=
  verifyEd25519Msg computedMerkleRoot sigRootRBytes sigRootRx sigRootRy sigRootS

def evalMalleableRejected : Bool :=
  !(verifyEd25519Msg (asciiToBytes jcs20932892) sig1RBytes sig1Rx sig1Ry (sig1S + ed25519L))

def evalFullKonu5Report : String :=
  "ZENODO_20932892_ED25519_OK=" ++ toString evalSig1Ok ++
  " | ZENODO_22599367_ED25519_OK=" ++ toString evalSig2Ok ++
  " | RFC9162_MERKLE_ROOT_OK=" ++ toString evalMerkleRootOk ++
  " | MERKLE_ROOT_ED25519_OK=" ++ toString evalSigRootOk ++
  " | MALLEABLE_S_REJECTED=" ++ toString evalMalleableRejected ++
  " | MERKLE_ROOT=" ++ bytesToHex computedMerkleRoot

#eval evalFullKonu5Report

end ProofGateKonu5ZenodoChronoLaw
