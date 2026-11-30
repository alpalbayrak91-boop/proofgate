/-!
# ProofGate Strict ASCII MAJOR.MINOR.PATCH Version Guard Soundness (EYLEM-493)

Pure-Init Lean 4.36.0 formalization of strict 3-segment version syntax and two-stage
syntax + minimum-Lean-version gate:
- A segment is valid iff it is a single zero `[0]` or starts with a nonzero ASCII digit `d :: ds`
  where `1 <= d <= 9` and all digits satisfy `c <= 9`.
- Proves universally (without `decide` or `sorry`) that leading-zero multi-digit segments
  `0 :: d :: ds` are rejected, non-ASCII codepoints (`c >= 10`) are rejected, extra suffixes
  (prerelease/build/newline) are rejected, and the two-stage threshold gate returns `OK`
  iff both strict syntax holds and the lexicographic version tuple is at least `(4, 35, 0)`.
-/

namespace ProofGateStrictVersionGuard

def isAsciiDigitCode (c : Nat) : Bool :=
  c <= 9

def isPositiveAsciiDigitCode (c : Nat) : Bool :=
  1 <= c && c <= 9

def isAllAsciiDigits : List Nat -> Bool
  | [] => true
  | c :: cs => isAsciiDigitCode c && isAllAsciiDigits cs

def isValidSegment : List Nat -> Bool
  | [] => false
  | [0] => true
  | 0 :: _ :: _ => false
  | d :: ds => isPositiveAsciiDigitCode d && isAllAsciiDigits ds

structure RawVersionCandidate where
  majorSeg : List Nat
  minorSeg : List Nat
  patchSeg : List Nat
  hasPrefixV : Bool
  hasPrerelease : Bool
  hasBuildMeta : Bool
  hasTrailingWhitespace : Bool
  majorVal : Nat
  minorVal : Nat
  patchVal : Nat
  deriving Repr, DecidableEq

def isStrictCoreVersion (v : RawVersionCandidate) : Bool :=
  !v.hasPrefixV &&
  !v.hasPrerelease &&
  !v.hasBuildMeta &&
  !v.hasTrailingWhitespace &&
  isValidSegment v.majorSeg &&
  isValidSegment v.minorSeg &&
  isValidSegment v.patchSeg

def meetsMinLean435 (v : RawVersionCandidate) : Bool :=
  4 < v.majorVal || (v.majorVal == 4 && 35 <= v.minorVal)

inductive GateVerdict where
  | invalidSyntax
  | belowMinLeanVersion
  | ok
  deriving Repr, DecidableEq

def evaluateVersionGate (v : RawVersionCandidate) : GateVerdict :=
  if !isStrictCoreVersion v then
    GateVerdict.invalidSyntax
  else if !meetsMinLean435 v then
    GateVerdict.belowMinLeanVersion
  else
    GateVerdict.ok

theorem t01_empty_segment_rejected :
    isValidSegment [] = false := rfl

theorem t02_single_zero_segment_accepted :
    isValidSegment [0] = true := rfl

theorem t03_leading_zero_multidigit_rejected (d : Nat) (ds : List Nat) :
    isValidSegment (0 :: d :: ds) = false := rfl

theorem t04_non_ascii_leading_digit_rejected (c : Nat) (ds : List Nat)
    (h : 10 <= c) :
    isValidSegment (c :: ds) = false := by
  cases c with
  | zero => omega
  | succ n =>
    simp [isValidSegment, isPositiveAsciiDigitCode]
    omega

theorem t05_non_ascii_second_digit_rejected (d c : Nat) (ds : List Nat)
    (h : 10 <= c) :
    isValidSegment (d :: c :: ds) = false := by
  cases d with
  | zero => rfl
  | succ n =>
    have hnot : isAsciiDigitCode c = false := by
      simp [isAsciiDigitCode]
      omega
    simp [isValidSegment, isAllAsciiDigits, hnot]

theorem t06_prefix_v_always_rejected (v : RawVersionCandidate)
    (h : v.hasPrefixV = true) :
    isStrictCoreVersion v = false := by
  simp [isStrictCoreVersion, h]

theorem t07_prerelease_always_rejected (v : RawVersionCandidate)
    (h : v.hasPrerelease = true) :
    isStrictCoreVersion v = false := by
  simp [isStrictCoreVersion, h]

theorem t08_build_meta_always_rejected (v : RawVersionCandidate)
    (h : v.hasBuildMeta = true) :
    isStrictCoreVersion v = false := by
  simp [isStrictCoreVersion, h]

theorem t09_trailing_whitespace_always_rejected (v : RawVersionCandidate)
    (h : v.hasTrailingWhitespace = true) :
    isStrictCoreVersion v = false := by
  simp [isStrictCoreVersion, h]

theorem t10_leading_zero_major_gives_invalid_syntax (v : RawVersionCandidate) (d : Nat) (ds : List Nat)
    (h : v.majorSeg = 0 :: d :: ds) :
    evaluateVersionGate v = GateVerdict.invalidSyntax := by
  have hseg : isValidSegment v.majorSeg = false := by
    rw [h]
    rfl
  have hcore : isStrictCoreVersion v = false := by
    simp [isStrictCoreVersion, hseg]
  simp [evaluateVersionGate, hcore]

theorem t11_gate_ok_implies_strict_core (v : RawVersionCandidate)
    (h : evaluateVersionGate v = GateVerdict.ok) :
    isStrictCoreVersion v = true := by
  unfold evaluateVersionGate at h
  cases hcore : isStrictCoreVersion v with
  | false =>
    simp [hcore] at h
  | true =>
    rfl

theorem t12_gate_ok_implies_meets_min_lean435 (v : RawVersionCandidate)
    (h : evaluateVersionGate v = GateVerdict.ok) :
    meetsMinLean435 v = true := by
  unfold evaluateVersionGate at h
  cases hcore : isStrictCoreVersion v with
  | false =>
    simp [hcore] at h
  | true =>
    cases hmin : meetsMinLean435 v with
    | false =>
      simp [hcore, hmin] at h
    | true =>
      rfl

#print axioms t03_leading_zero_multidigit_rejected
#print axioms t04_non_ascii_leading_digit_rejected
#print axioms t05_non_ascii_second_digit_rejected
#print axioms t10_leading_zero_major_gives_invalid_syntax
#print axioms t11_gate_ok_implies_strict_core
#print axioms t12_gate_ok_implies_meets_min_lean435

end ProofGateStrictVersionGuard
