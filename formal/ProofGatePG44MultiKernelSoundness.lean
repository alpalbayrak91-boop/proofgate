-- SPDX-License-Identifier: MIT
/-!
ProofGatePG44MultiKernelSoundness.lean

WHAT THIS FILE PROVES (Universal Pure-Init Lean 4.36.0, no Mathlib):
  1. Exact 4-kernel, 3-runtime (C++, Rust, Lean) quorum soundness & completeness:
     - Acceptance requires ALL 4 independent kernels (leanchecker-paranoid, nanoda_bin,
       con-leche, con-ron) to pass AND all 3 distinct runtimes (cpp, rust, lean) to pass.
     - Any single kernel failure (in particular, losing con-leche while both Rust kernels
       and C++ pass) strictly drops distinct runtimes below 3 or kernel count below 4
       and forces REJECT.
  2. Preflight fail-closed monotonicity for DR-KONU-PG-44 Traps 1, 2, 3 and Hardening
     vectors H1..H9 (empty/whitespace NDJSON, disallowed axiom / sorryAx, duplicate JSON
     key, non-dict line, name-table shadowing, isUnsafe declaration, empty required_decls,
     Trap-3 lean4lean substitution ban, H8 single-segment dot/control smuggling, and
     H9 non-boolean isUnsafe type confusion).
  3. Kernel-side count guard (Trap-2 & H10 silent/undercount stub): if any kernel reports
     fewer accepted declarations than requiredDeclsCount (or 0), or a declaration-reporting
     kernel omits its count, quorum acceptance is impossible.

WHAT THIS FILE DOES NOT PROVE:
  - It does NOT verify the C++/Rust/Lean source code or machine binaries of
    leanchecker-paranoid, nanoda_bin, con-leche, or con-ron.
  - It does NOT verify OS subprocess invocation, filesystem I/O, or JSON string parsing
    inside CPython; it formalizes the discrete decision policy and quorum arithmetic
    implemented in proofgate/pg44_multikernel_replay_gate.py.
-/

namespace ProofGatePG44

/-- Preflight status extracted from an NDJSON export stream. -/
structure PreflightState where
  nonEmptyStream      : Bool
  validMetaAndJson    : Bool
  noDuplicateKeys     : Bool
  noNameShadowing     : Bool
  noDotOrCtrlSmuggle  : Bool
  validUnsafeBoolType : Bool
  noUnsafeDecls       : Bool
  noDisallowedAxiom   : Bool
  nonEmptyRequired    : Bool
  allRequiredFound    : Bool
  noBannedLean4Lean   : Bool
  deriving DecidableEq, Repr

/-- Individual kernel verdict for the 4-kernel, 3-runtime quorum.
    Runtime mapping:
      - leancheckerParanoid : C++
      - nanodaBin           : Rust
      - conLeche            : Lean
      - conRon              : Rust
-/
structure QuorumState where
  leancheckerParanoidOk : Bool
  nanodaBinOk           : Bool
  conLecheOk            : Bool
  conRonOk              : Bool
  declCountReportedOk   : Bool
  minAcceptedDecls      : Nat
  requiredDeclsCount    : Nat
  deriving DecidableEq, Repr

def preflightOk (p : PreflightState) : Bool :=
  p.nonEmptyStream &&
  p.validMetaAndJson &&
  p.noDuplicateKeys &&
  p.noNameShadowing &&
  p.noDotOrCtrlSmuggle &&
  p.validUnsafeBoolType &&
  p.noUnsafeDecls &&
  p.noDisallowedAxiom &&
  p.nonEmptyRequired &&
  p.allRequiredFound &&
  p.noBannedLean4Lean

def boolNat : Bool -> Nat
  | true  => 1
  | false => 0

def cppRuntimeOk (q : QuorumState) : Bool := q.leancheckerParanoidOk
def rustRuntimeOk (q : QuorumState) : Bool := q.nanodaBinOk || q.conRonOk
def leanRuntimeOk (q : QuorumState) : Bool := q.conLecheOk

def kernelsPassed (q : QuorumState) : Nat :=
  boolNat q.leancheckerParanoidOk +
  boolNat q.nanodaBinOk +
  boolNat q.conLecheOk +
  boolNat q.conRonOk

def distinctRuntimesPassed (q : QuorumState) : Nat :=
  boolNat (cppRuntimeOk q) +
  boolNat (rustRuntimeOk q) +
  boolNat (leanRuntimeOk q)

def quorumAccept (p : PreflightState) (q : QuorumState) : Bool :=
  preflightOk p &&
  decide (kernelsPassed q = 4) &&
  decide (distinctRuntimesPassed q = 3) &&
  q.declCountReportedOk &&
  decide (q.requiredDeclsCount > 0) &&
  decide (q.minAcceptedDecls >= q.requiredDeclsCount)

/-- Theorem 1: Distinct runtime count is always bounded by 3 (never 4, closing the
    two-Rust-runtime double-counting bug). -/
theorem distinctRuntimes_le_three (q : QuorumState) :
    distinctRuntimesPassed q <= 3 := by
  unfold distinctRuntimesPassed
  cases cppRuntimeOk q <;> cases rustRuntimeOk q <;> cases leanRuntimeOk q <;> simp [boolNat]

/-- Theorem 2: Kernel count is always bounded by 4. -/
theorem kernelsPassed_le_four (q : QuorumState) :
    kernelsPassed q <= 4 := by
  unfold kernelsPassed
  cases q.leancheckerParanoidOk <;> cases q.nanodaBinOk <;> cases q.conLecheOk <;> cases q.conRonOk <;> simp [boolNat]

/-- Theorem 3: If con-leche (Lean runtime) fails, distinct runtimes <= 2 even when
    both Rust kernels (nanoda_bin, con-ron) and C++ (leanchecker-paranoid) pass. -/
theorem conLeche_fail_drops_runtimes_le_two (q : QuorumState)
    (h : q.conLecheOk = false) :
    distinctRuntimesPassed q <= 2 := by
  unfold distinctRuntimesPassed leanRuntimeOk
  rw [h]
  cases cppRuntimeOk q <;> cases rustRuntimeOk q <;> simp [boolNat]

/-- Theorem 4: If leanchecker-paranoid (C++ runtime) fails, distinct runtimes <= 2. -/
theorem cpp_fail_drops_runtimes_le_two (q : QuorumState)
    (h : q.leancheckerParanoidOk = false) :
    distinctRuntimesPassed q <= 2 := by
  unfold distinctRuntimesPassed cppRuntimeOk
  rw [h]
  cases rustRuntimeOk q <;> cases leanRuntimeOk q <;> simp [boolNat]

/-- Theorem 5: If both Rust kernels fail, distinct runtimes <= 2. -/
theorem both_rust_fail_drops_runtimes_le_two (q : QuorumState)
    (h1 : q.nanodaBinOk = false) (h2 : q.conRonOk = false) :
    distinctRuntimesPassed q <= 2 := by
  unfold distinctRuntimesPassed rustRuntimeOk
  rw [h1, h2]
  cases cppRuntimeOk q <;> cases leanRuntimeOk q <;> simp [boolNat]

/-- Theorem 6: Trap-2 (empty/whitespace NDJSON) unconditionally forces REJECT. -/
theorem trap2_empty_rejects (p : PreflightState) (q : QuorumState)
    (h : p.nonEmptyStream = false) :
    quorumAccept p q = false := by
  unfold quorumAccept preflightOk
  simp [h]

/-- Theorem 7: Trap-1 (sorryAx or disallowed custom axiom) unconditionally forces REJECT. -/
theorem trap1_disallowed_axiom_rejects (p : PreflightState) (q : QuorumState)
    (h : p.noDisallowedAxiom = false) :
    quorumAccept p q = false := by
  unfold quorumAccept preflightOk
  simp [h]

/-- Theorem 8: Trap-3 (lean4lean substitution) unconditionally forces REJECT. -/
theorem trap3_lean4lean_rejects (p : PreflightState) (q : QuorumState)
    (h : p.noBannedLean4Lean = false) :
    quorumAccept p q = false := by
  unfold quorumAccept preflightOk
  simp [h]

/-- Theorem 9: Hardening H1 (duplicate JSON keys) unconditionally forces REJECT. -/
theorem h1_duplicate_key_rejects (p : PreflightState) (q : QuorumState)
    (h : p.noDuplicateKeys = false) :
    quorumAccept p q = false := by
  unfold quorumAccept preflightOk
  simp [h]

/-- Theorem 10: Hardening H3 (name-table shadowing) unconditionally forces REJECT. -/
theorem h3_name_shadowing_rejects (p : PreflightState) (q : QuorumState)
    (h : p.noNameShadowing = false) :
    quorumAccept p q = false := by
  unfold quorumAccept preflightOk
  simp [h]

/-- Theorem 11: Hardening H4 (isUnsafe declaration) unconditionally forces REJECT. -/
theorem h4_unsafe_decl_rejects (p : PreflightState) (q : QuorumState)
    (h : p.noUnsafeDecls = false) :
    quorumAccept p q = false := by
  unfold quorumAccept preflightOk
  simp [h]

/-- Theorem 12: Hardening H5 (empty required_decls) unconditionally forces REJECT. -/
theorem h5_empty_required_rejects (p : PreflightState) (q : QuorumState)
    (h : p.nonEmptyRequired = false) :
    quorumAccept p q = false := by
  unfold quorumAccept preflightOk
  simp [h]

/-- Theorem 13: Hardening H8 (single-segment dot/control smuggling) forces REJECT. -/
theorem h8_dot_smuggle_rejects (p : PreflightState) (q : QuorumState)
    (h : p.noDotOrCtrlSmuggle = false) :
    quorumAccept p q = false := by
  unfold quorumAccept preflightOk
  simp [h]

/-- Theorem 14: Hardening H9 (non-boolean isUnsafe type) forces REJECT. -/
theorem h9_nonbool_unsafe_rejects (p : PreflightState) (q : QuorumState)
    (h : p.validUnsafeBoolType = false) :
    quorumAccept p q = false := by
  unfold quorumAccept preflightOk
  simp [h]

/-- Theorem 15: Hardening H10 (silent no-op stub omitting decl count) forces REJECT. -/
theorem h10_silent_stub_rejects (p : PreflightState) (q : QuorumState)
    (h : q.declCountReportedOk = false) :
    quorumAccept p q = false := by
  unfold quorumAccept
  simp [h]

/-- Theorem 16: Hardening H10 (undercount: accepted < required) forces REJECT. -/
theorem h10_undercount_rejects (p : PreflightState) (q : QuorumState)
    (h : q.minAcceptedDecls < q.requiredDeclsCount) :
    quorumAccept p q = false := by
  unfold quorumAccept
  have hnot : ¬ (q.minAcceptedDecls >= q.requiredDeclsCount) := by omega
  simp [hnot]

/-- Theorem 17: Zero accepted declarations reported by any kernel forces REJECT. -/
theorem zero_accepted_decls_rejects (p : PreflightState) (q : QuorumState)
    (h : q.minAcceptedDecls = 0) :
    quorumAccept p q = false := by
  unfold quorumAccept
  rw [h]
  cases hreq : q.requiredDeclsCount with
  | zero => simp
  | succ k => simp

/-- Theorem 18: Exact characterization of ACCEPT (soundness and completeness). -/
theorem quorumAccept_iff (p : PreflightState) (q : QuorumState) :
    quorumAccept p q = true <->
      (preflightOk p = true /\
       q.leancheckerParanoidOk = true /\
       q.nanodaBinOk = true /\
       q.conLecheOk = true /\
       q.conRonOk = true /\
       q.declCountReportedOk = true /\
       q.requiredDeclsCount > 0 /\
       q.minAcceptedDecls >= q.requiredDeclsCount) := by
  unfold quorumAccept kernelsPassed distinctRuntimesPassed cppRuntimeOk rustRuntimeOk leanRuntimeOk
  cases preflightOk p <;>
  cases q.leancheckerParanoidOk <;>
  cases q.nanodaBinOk <;>
  cases q.conLecheOk <;>
  cases q.conRonOk <;>
  cases q.declCountReportedOk <;>
  simp [boolNat]


/-- Single codepoint validity predicate matching `_is_valid_name_segment`: rejects
    dot (46), C0 controls (< 32), DEL/C1 controls (127..159), and Unicode Category C,
    while allowing printable ASCII and Unicode mathematical letters such as alpha (945). -/
def validSegmentCodepoint (cp : Nat) (isUnicodeCtrl : Bool) : Bool :=
  (cp != 46) && decide (32 <= cp) && !(decide (127 <= cp) && decide (cp < 160)) && !isUnicodeCtrl

/-- Theorem 19 (PG44-D0 closure): Printable Unicode identifiers (e.g. alpha = 945, non-control)
    are accepted while literal dot (46) and control codepoints (< 32 or 127..159 or Category C)
    are strictly rejected. -/
theorem unicode_ident_valid_and_ctrl_dot_rejected :
    validSegmentCodepoint 945 false = true ∧
    validSegmentCodepoint 46 false = false ∧
    (forall cp, cp < 32 -> forall c, validSegmentCodepoint cp c = false) ∧
    (forall cp, 127 <= cp -> cp < 160 -> forall c, validSegmentCodepoint cp c = false) ∧
    (forall cp, validSegmentCodepoint cp true = false) := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · intro cp hlt c
    unfold validSegmentCodepoint
    have hnot : ¬ (32 <= cp) := by omega
    simp [hnot]
  · intro cp hge hlt c
    unfold validSegmentCodepoint
    simp [hge, hlt]
  · intro cp
    unfold validSegmentCodepoint
    simp

/-- Theorem 20 (PG44-D5 closure): Order-preserving deduplication of duplicate `required_decls`
    (`1 <= dedupCount <= minAccepted < rawDupCount`) eliminates false-positive H10 undercount
    rejections when all 4 kernels and preflight succeed. -/
theorem dedup_required_avoids_false_h10_reject (p : PreflightState) (q : QuorumState)
    (rawDupCount dedupCount : Nat)
    (hpre : preflightOk p = true)
    (hk1 : q.leancheckerParanoidOk = true)
    (hk2 : q.nanodaBinOk = true)
    (hk3 : q.conLecheOk = true)
    (hk4 : q.conRonOk = true)
    (hrep : q.declCountReportedOk = true)
    (hpos : 0 < dedupCount)
    (hacc : dedupCount <= q.minAcceptedDecls)
    (hdup : q.minAcceptedDecls < rawDupCount) :
    quorumAccept p { q with requiredDeclsCount := rawDupCount } = false ∧
    quorumAccept p { q with requiredDeclsCount := dedupCount } = true := by
  constructor
  · exact h10_undercount_rejects p { q with requiredDeclsCount := rawDupCount } hdup
  · rw [quorumAccept_iff]
    exact ⟨hpre, hk1, hk2, hk3, hk4, hrep, hpos, hacc⟩

end ProofGatePG44

#print axioms ProofGatePG44.distinctRuntimes_le_three
#print axioms ProofGatePG44.kernelsPassed_le_four
#print axioms ProofGatePG44.conLeche_fail_drops_runtimes_le_two
#print axioms ProofGatePG44.cpp_fail_drops_runtimes_le_two
#print axioms ProofGatePG44.both_rust_fail_drops_runtimes_le_two
#print axioms ProofGatePG44.trap2_empty_rejects
#print axioms ProofGatePG44.trap1_disallowed_axiom_rejects
#print axioms ProofGatePG44.trap3_lean4lean_rejects
#print axioms ProofGatePG44.h1_duplicate_key_rejects
#print axioms ProofGatePG44.h3_name_shadowing_rejects
#print axioms ProofGatePG44.h4_unsafe_decl_rejects
#print axioms ProofGatePG44.h5_empty_required_rejects
#print axioms ProofGatePG44.h8_dot_smuggle_rejects
#print axioms ProofGatePG44.h9_nonbool_unsafe_rejects
#print axioms ProofGatePG44.h10_silent_stub_rejects
#print axioms ProofGatePG44.h10_undercount_rejects
#print axioms ProofGatePG44.zero_accepted_decls_rejects
#print axioms ProofGatePG44.quorumAccept_iff
#print axioms ProofGatePG44.unicode_ident_valid_and_ctrl_dot_rejected
#print axioms ProofGatePG44.dedup_required_avoids_false_h10_reject
