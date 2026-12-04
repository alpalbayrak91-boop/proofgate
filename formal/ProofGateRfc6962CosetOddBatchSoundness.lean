-- SPDX-FileCopyrightText: 2026 Alp Albayrak
-- SPDX-License-Identifier: MIT
/-!
# ProofGate RFC 6962 + Ed25519 Coset Decomposition, Odd-Scalar Batch & Dyadic Frontier Soundness

Formalizes the algebraic and structural invariants of proofgate/rfc6962_olean_merkle.py
and tools/cf_vaieg_v2_webcrypto_worker.js (EYLEM-61419 / STRAT-4A356516DE):
  1. Chinese Remainder Theorem (CRT) torsion extraction T_k = [5]([L](A_0 + T_k))
     on E(F_p)[8L] = G_L x E[8] using L % 8 = 5 and (5 * 5) % 8 = 1.
  2. Prime-subgroup key admission ([L]A = O and A != O) vs [8]-cofactor torsion erasure,
     proving why coset keys A_0 + T_k (k != 0) cause consensus splits without [L]A = O.
  3. Exact CRT projection A_0 = A - T_k onto G_L and lossless coset reconstruction.
  4. Universal odd-weight (z = 2 * u + 1) torsion preservation across E[8], paired with
     the z = 2, t = 4 (T_2) even-weight torsion cancellation counterexample.
  5. Length-prefixed Fiat-Shamir V72 batch transcript injectivity over arbitrary byte messages.
  6. StreamingDyadicFrontier append-only dyadic peak leaf-span conservation.

Pure Lean 4.36.0 (Init only, --trust=0, -DwarningAsError=true, zero sorry, zero decide).
-/

set_option autoImplicit false

namespace ProofGate.Rfc6962CosetOddBatch

/-- Points on the 8L-torsion group G_L x E[8], parameterized by prime subgroup order L. -/
structure Point8L where
  a0 : Nat
  torsion : Nat
  hTorsion : torsion < 8
  deriving DecidableEq, Repr

/-- Extensionality for Point8L (proof irrelevance on hTorsion). -/
theorem Point8L.ext {p q : Point8L} (ha : p.a0 = q.a0) (ht : p.torsion = q.torsion) : p = q := by
  cases p
  cases q
  simp only at ha ht
  subst ha ht
  rfl

/-- Group identity O = (0, 0) on G_L x E[8]. -/
def zeroPoint8L : Point8L :=
  { a0 := 0, torsion := 0, hTorsion := by omega }

/-- Componentwise addition on (Z / L Z) x (Z / 8 Z). -/
def addPoint8L (L : Nat) (p q : Point8L) : Point8L :=
  { a0 := (p.a0 + q.a0) % L
    torsion := (p.torsion + q.torsion) % 8
    hTorsion := by omega }

/-- Negation on (Z / L Z) x (Z / 8 Z). -/
def negPoint8L (L : Nat) (p : Point8L) : Point8L :=
  { a0 := (L - (p.a0 % L)) % L
    torsion := (8 - p.torsion) % 8
    hTorsion := by omega }

/-- Scalar multiplication [k]P on (Z / L Z) x (Z / 8 Z). -/
def smulPoint8L (L k : Nat) (p : Point8L) : Point8L :=
  { a0 := (k * p.a0) % L
    torsion := (k * p.torsion) % 8
    hTorsion := by omega }

/-- Extract the torsion point T_k = [5]([L]P) via L % 8 = 5 and (5 * 5) % 8 = 1. -/
def extractTorsion8L (L : Nat) (p : Point8L) : Point8L :=
  smulPoint8L L 5 (smulPoint8L L L p)

/-- Project P = A_0 + T_k onto its unique prime-subgroup component A_0 = P - T_k. -/
def projectPrimeSubgroup8L (L : Nat) (p : Point8L) : Point8L :=
  addPoint8L L p (negPoint8L L (extractTorsion8L L p))

/-- Guard predicate matching verify_prime_subgroup_key: P != O and [L]P = O. -/
def verifyPrimeSubgroup8L (L : Nat) (p : Point8L) : Prop :=
  p ≠ zeroPoint8L ∧ smulPoint8L L L p = zeroPoint8L

/-- Theorem 1: For any L = 8 * q + 5 (such as Ed25519 prime L), (L * 5) % 8 = 1. -/
theorem ed25519_l_inv_mod8 (q : Nat) :
    ((8 * q + 5) * 5) % 8 = 1 := by
  omega

/-- Linearized helper: ((8 * q + 5) * t) % 8 = (5 * t) % 8. -/
theorem mul_8q5_mod8 (q t : Nat) :
    ((8 * q + 5) * t) % 8 = (5 * t) % 8 := by
  have hexp : (8 * q + 5) * t = 5 * t + 8 * (q * t) := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_comm]
  rw [hexp, Nat.add_mul_mod_self_left]

/-- Theorem 2 (CRT Torsion Recovery): [5]([L]P) recovers (0, p.torsion) for every P. -/
theorem extractTorsion8L_exact (q : Nat) (p : Point8L) :
    extractTorsion8L (8 * q + 5) p =
      { a0 := 0, torsion := p.torsion, hTorsion := p.hTorsion } := by
  apply Point8L.ext
  · simp only [extractTorsion8L, smulPoint8L, Nat.mul_mod_right, Nat.mul_zero, Nat.zero_mod]
  · simp only [extractTorsion8L, smulPoint8L]
    rw [mul_8q5_mod8]
    have hlt : p.torsion < 8 := p.hTorsion
    omega

/-- Theorem 3 ([L]P = O Characterizes Zero Coset): [L]P = O iff p.torsion = 0. -/
theorem smulL_eq_zero_iff_torsion_zero (q : Nat) (p : Point8L) :
    smulPoint8L (8 * q + 5) (8 * q + 5) p = zeroPoint8L ↔ p.torsion = 0 := by
  have hlt : p.torsion < 8 := p.hTorsion
  constructor
  · intro h
    have htor : ((8 * q + 5) * p.torsion) % 8 = 0 := congrArg Point8L.torsion h
    rw [mul_8q5_mod8] at htor
    omega
  · intro htor
    apply Point8L.ext
    · simp only [smulPoint8L, zeroPoint8L, Nat.mul_mod_right]
    · simp only [smulPoint8L, zeroPoint8L]
      rw [mul_8q5_mod8, htor]

/-- Theorem 4 (Prime-Subgroup Admission Soundness & Completeness):
    verifyPrimeSubgroup8L holds iff p.torsion = 0 and p.a0 != 0, rejecting the identity,
    all 7 non-zero torsion points, and all 7 non-trivial cosets A_0 + T_k. -/
theorem verifyPrimeSubgroup8L_iff (q : Nat) (p : Point8L) :
    verifyPrimeSubgroup8L (8 * q + 5) p ↔ (p.torsion = 0 ∧ p.a0 ≠ 0) := by
  unfold verifyPrimeSubgroup8L
  rw [smulL_eq_zero_iff_torsion_zero]
  constructor
  · rintro ⟨hne, htor⟩
    refine ⟨htor, ?_⟩
    intro ha0
    apply hne
    exact Point8L.ext ha0 htor
  · rintro ⟨htor, ha0⟩
    refine ⟨?_, htor⟩
    intro heq
    apply ha0
    exact congrArg Point8L.a0 heq

/-- Theorem 5 (Cofactor-8 Torsion Erasure / Consensus Split Root Cause):
    Multiplying by cofactor 8 zeroes every torsion coset t < 8, making A_0 + T_k
    indistinguishable from A_0 under [8]-cofactored checks even when p.torsion != 0. -/
theorem cofactor8_annihilates_all_cosets (L : Nat) (p : Point8L) :
    (smulPoint8L L 8 p).torsion = 0 := by
  unfold smulPoint8L
  simp only
  omega

/-- Theorem 6 (Exact CRT Projection & Lossless Coset Decomposition):
    projectPrimeSubgroup8L produces a torsion-free point in G_L (torsion = 0) and
    adding extractTorsion8L reconstructs p whenever p.a0 < L. -/
theorem crt_projection_torsion_zero_and_reconstructs (q : Nat) (p : Point8L)
    (ha0 : p.a0 < 8 * q + 5) :
    (projectPrimeSubgroup8L (8 * q + 5) p).torsion = 0 ∧
      addPoint8L (8 * q + 5)
        (projectPrimeSubgroup8L (8 * q + 5) p)
        (extractTorsion8L (8 * q + 5) p) = p := by
  have hex := extractTorsion8L_exact q p
  have hlt : p.torsion < 8 := p.hTorsion
  have htor0 : (p.torsion + (8 - p.torsion) % 8) % 8 = 0 := by omega
  have hz : (8 * q + 5 - 0 % (8 * q + 5)) % (8 * q + 5) = 0 := by
    simp only [Nat.zero_mod, Nat.sub_zero, Nat.mod_self]
  constructor
  · unfold projectPrimeSubgroup8L
    rw [hex]
    simp only [addPoint8L, negPoint8L]
    exact htor0
  · apply Point8L.ext
    · unfold projectPrimeSubgroup8L
      rw [hex]
      simp only [addPoint8L, negPoint8L, hz, Nat.add_zero]
      rw [Nat.mod_eq_of_lt ha0, Nat.mod_eq_of_lt ha0]
    · unfold projectPrimeSubgroup8L
      rw [hex]
      simp only [addPoint8L, negPoint8L]
      omega

/-- Theorem 7 (Odd-Scalar Batch Weight Torsion Preservation):
    Every odd weight z = 2 * u + 1 (z ||| 1) preserves non-zero torsion in Z / 8 Z:
    ((2 * u + 1) * t) % 8 = 0 iff t = 0 for all u : Nat and t < 8. -/
theorem odd_weight_torsion_zero_iff (u t : Nat) (ht : t < 8) :
    ((2 * u + 1) * t) % 8 = 0 ↔ t = 0 := by
  constructor
  · intro h
    have hdiv : 4 * (u / 4) + u % 4 = u := Nat.div_add_mod u 4
    have hrem : u % 4 < 4 := Nat.mod_lt u (by omega)
    have hlin : (2 * u + 1) * t = (2 * (u % 4) + 1) * t + 8 * ((u / 4) * t) := by
      have h2u : 2 * u + 1 = 8 * (u / 4) + (2 * (u % 4) + 1) := by omega
      rw [h2u, Nat.add_mul, Nat.mul_assoc, Nat.add_comm]
    rw [hlin, Nat.add_mul_mod_self_left] at h
    have hcases : u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3 := by omega
    rcases hcases with hr | hr | hr | hr <;> rw [hr] at h <;> omega
  · intro ht0
    rw [ht0, Nat.mul_zero]

/-- Theorem 8 (Even-Weight Forged-R Counterexample):
    An even weight z = 2 annihilates the order-2 torsion element t = 4 (T_2),
    demonstrating why enforce_odd_weights=False accepts forged R_prime = R + T_2 signatures. -/
theorem even_weight_two_annihilates_order2_torsion :
    ∃ t : Nat, t < 8 ∧ t ≠ 0 ∧ (2 * t) % 8 = 0 := by
  exact ⟨4, by omega, by omega, by omega⟩

/-! ## Fiat-Shamir V72 Length-Prefixed Transcript Injectivity -/

/-- Abstract batch item (pub, sig, msg) with arbitrary variable-length message msg. -/
structure BatchTranscriptItem where
  pub : Nat
  sig : Nat
  msg : List Nat
  deriving DecidableEq, Repr

/-- Length-prefixed encoding [pub, sig, msg.length] ++ msg of a single batch item. -/
def encodeItem (it : BatchTranscriptItem) : List Nat :=
  it.pub :: it.sig :: it.msg.length :: it.msg

/-- Full batch transcript stream encoding concatMap encodeItem items. -/
def encodeItems : List BatchTranscriptItem → List Nat
  | [] => []
  | it :: rest => encodeItem it ++ encodeItems rest

def encodeTranscriptV72 (items : List BatchTranscriptItem) : List Nat :=
  items.length :: encodeItems items

/-- Lemma: Equal-length prefixes of xs1 ++ ys1 = xs2 ++ ys2 split uniquely. -/
theorem append_inj_of_length_eq :
    ∀ (xs1 xs2 ys1 ys2 : List Nat),
      xs1.length = xs2.length →
      xs1 ++ ys1 = xs2 ++ ys2 →
      xs1 = xs2 ∧ ys1 = ys2
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | a :: xs1, b :: xs2, ys1, ys2, hlen, h => by
      simp only [List.cons_append, List.cons.injEq] at h
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have ⟨hxs, hys⟩ := append_inj_of_length_eq xs1 xs2 ys1 ys2 hlen h.2
      rw [h.1, hxs]
      exact ⟨rfl, hys⟩

/-- Theorem 9: encodeItems is injective across arbitrary variable-length messages,
    blocking message-boundary concatenation collisions and s_0 <-> s_1 cross-item swaps. -/
theorem encodeItems_injective :
    ∀ (l1 l2 : List BatchTranscriptItem),
      encodeItems l1 = encodeItems l2 → l1 = l2
  | [], [] => fun _ => rfl
  | [], _ :: _ => by
      unfold encodeItems encodeItem
      intro h
      cases h
  | _ :: _, [] => by
      unfold encodeItems encodeItem
      intro h
      cases h
  | it1 :: rest1, it2 :: rest2 => by
      unfold encodeItems encodeItem
      simp only [List.cons_append, List.cons.injEq]
      rintro ⟨hpub, hsig, hlen, htail⟩
      have ⟨hmsg, hrest_enc⟩ :=
        append_inj_of_length_eq it1.msg it2.msg (encodeItems rest1) (encodeItems rest2) hlen htail
      have hit : it1 = it2 := by
        cases it1
        cases it2
        simp only at hpub hsig hmsg
        subst hpub hsig hmsg
        rfl
      have hrest := encodeItems_injective rest1 rest2 hrest_enc
      subst hit hrest
      exact ⟨rfl, rfl⟩

/-- Theorem 10 (OP-K4-ODD-BATCH-TRANSCRIPT-V72 Full Stream Injectivity):
    Distinct batch item sequences never collide in the pre-hash transcript encoding. -/
theorem encodeTranscriptV72_injective (l1 l2 : List BatchTranscriptItem)
    (h : encodeTranscriptV72 l1 = encodeTranscriptV72 l2) :
    l1 = l2 := by
  unfold encodeTranscriptV72 at h
  simp only [List.cons.injEq] at h
  exact encodeItems_injective l1 l2 h.2

/-! ## StreamingDyadicFrontier Span & Root Conservation -/

/-- A dyadic Merkle peak storing span = 2^k leaf count and root digest hash. -/
structure DyadicPeak (Digest : Type) where
  span : Nat
  hash : Digest
  deriving DecidableEq, Repr

/-- Total number of leaves represented across a frontier stack (stored right-to-left / top-first). -/
def frontierLeafSum {Digest : Type} : List (DyadicPeak Digest) → Nat
  | [] => 0
  | pk :: rest => pk.span + frontierLeafSum rest

/-- Recursive carry merge of StreamingDyadicFrontier.append_leaf_hash (with stack head = rightmost peak). -/
def mergePeakStack {Digest : Type} (nodeHash : Digest → Digest → Digest)
    (carrySpan : Nat) (carryHash : Digest) : List (DyadicPeak Digest) → List (DyadicPeak Digest)
  | [] => [{ span := carrySpan, hash := carryHash }]
  | top :: rest =>
      if top.span == carrySpan then
        mergePeakStack nodeHash (carrySpan + carrySpan) (nodeHash top.hash carryHash) rest
      else
        { span := carrySpan, hash := carryHash } :: top :: rest

/-- Append a single leaf digest (span = 1) into the dyadic frontier stack. -/
def appendFrontierLeaf {Digest : Type} (nodeHash : Digest → Digest → Digest)
    (stack : List (DyadicPeak Digest)) (leafHash : Digest) : List (DyadicPeak Digest) :=
  mergePeakStack nodeHash 1 leafHash stack

/-- Fold right-to-left peak stack into the RFC 6962 Merkle Tree Hash root. -/
def foldFrontierRoot {Digest : Type} (emptyHash : Digest) (nodeHash : Digest → Digest → Digest) :
    List (DyadicPeak Digest) → Digest
  | [] => emptyHash
  | [pk] => pk.hash
  | rightPk :: leftRest =>
      leftRest.foldl (fun acc leftPk => nodeHash leftPk.hash acc) rightPk.hash

/-- Lemma: mergePeakStack adds exactly carrySpan leaves to frontierLeafSum. -/
theorem mergePeakStack_leafSum {Digest : Type} (nodeHash : Digest → Digest → Digest) :
    ∀ (stack : List (DyadicPeak Digest)) (carrySpan : Nat) (carryHash : Digest),
      frontierLeafSum (mergePeakStack nodeHash carrySpan carryHash stack) =
        carrySpan + frontierLeafSum stack
  | [], carrySpan, carryHash => by
      simp only [mergePeakStack, frontierLeafSum, Nat.add_zero]
  | top :: rest, carrySpan, carryHash => by
      unfold mergePeakStack
      by_cases hEq : (top.span == carrySpan) = true
      · simp only [hEq, ite_true]
        have hSpan : top.span = carrySpan := beq_iff_eq.mp hEq
        rw [mergePeakStack_leafSum nodeHash rest (carrySpan + carrySpan) (nodeHash top.hash carryHash)]
        simp only [frontierLeafSum, hSpan]
        omega
      · have hFalse : (top.span == carrySpan) = false := Bool.eq_false_iff.mpr hEq
        simp only [hFalse, Bool.false_eq_true, ite_false, frontierLeafSum]

/-- Theorem 11 (StreamingDyadicFrontier Exact Leaf Conservation):
    Every appendFrontierLeaf step increments the total represented leaf count by exactly 1. -/
theorem appendFrontierLeaf_leafSum {Digest : Type} (nodeHash : Digest → Digest → Digest)
    (stack : List (DyadicPeak Digest)) (leafHash : Digest) :
    frontierLeafSum (appendFrontierLeaf nodeHash stack leafHash) =
      frontierLeafSum stack + 1 := by
  unfold appendFrontierLeaf
  rw [mergePeakStack_leafSum]
  omega

/-- Theorem 12 (StreamingDyadicFrontier 3-Leaf RFC 6962 Root Equivalence):
    Appending three leaves h0, h1, h2 produces exact RFC 6962 root nodeHash (nodeHash h0 h1) h2. -/
theorem frontier_three_leaves_rfc6962_root {Digest : Type}
    (emptyHash : Digest) (nodeHash : Digest → Digest → Digest) (h0 h1 h2 : Digest) :
    let s1 := appendFrontierLeaf nodeHash [] h0
    let s2 := appendFrontierLeaf nodeHash s1 h1
    let s3 := appendFrontierLeaf nodeHash s2 h2
    foldFrontierRoot emptyHash nodeHash s3 = nodeHash (nodeHash h0 h1) h2 := by
  rfl

#print axioms Point8L.ext
#print axioms ed25519_l_inv_mod8
#print axioms mul_8q5_mod8
#print axioms extractTorsion8L_exact
#print axioms smulL_eq_zero_iff_torsion_zero
#print axioms verifyPrimeSubgroup8L_iff
#print axioms cofactor8_annihilates_all_cosets
#print axioms crt_projection_torsion_zero_and_reconstructs
#print axioms odd_weight_torsion_zero_iff
#print axioms even_weight_two_annihilates_order2_torsion
#print axioms append_inj_of_length_eq
#print axioms encodeItems_injective
#print axioms encodeTranscriptV72_injective
#print axioms mergePeakStack_leafSum
#print axioms appendFrontierLeaf_leafSum
#print axioms frontier_three_leaves_rfc6962_root

end ProofGate.Rfc6962CosetOddBatch
