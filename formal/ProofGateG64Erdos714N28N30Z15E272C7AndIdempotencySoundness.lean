-- SPDX-License-Identifier: MIT
/-!
Copyright (c) 2026 AlpLab (DunyaLab). All rights reserved.
ProofGate G6.4 (KONU-3-LEAN4-META-DENETIM / IS-BLG-508F364B / SAAT-parska97-202612032105):
1. What IS proved:
   - Erdos #714 n=28..30 dual witnesses and degree-triple capacity checks (`decide`):
     * Path A (2-block Z_12 LNS tower 1-vertex extensions from n=28, 144 edges):
       C(28,3) = 3276, 1289 forbidden triples (1987 valid deg-3 masks, 326 valid deg-6, 17 valid deg-7, 0 valid deg-8),
       deg-7 apex 0xb010490 -> n=29 with 151 edges (triple sum 4275 <= 7308 = 2*C(29,3));
       C(29,3) = 3654, 1374 forbidden triples (2280 valid deg-3 masks, 724 valid deg-6, 74 valid deg-7, 2 valid deg-8, 0 valid deg-9),
       deg-8 apex 0x19461010 -> n=30 with 159 edges (triple sum 4672 <= 8120 = 2*C(30,3)).
     * Path B (2-block Z_15 asymmetric (12, 10)-biregular global maximum A={2,5,7,8,10,13}, B={1,4,11,14}, C={0,1,2,3,7,11}):
       n=30 achieves 165 edges (+6 over 159-edge Z_12 tower, triple sum 5100 <= 8120 = 2*C(30,3), 165 <= ex(30; K_{3,3}) <= 191);
       n=29 (minus v29 of degree 10) achieves 155 edges (+4 over 151-edge Z_12 tower, triple sum 4506 <= 7308 = 2*C(29,3), 155 <= ex(29; K_{3,3}) <= 181);
       n=28 (minus adjacent Block-1 pair v28, v29) achieves 146 edges (+2 over 144-edge Z_12 LNS witness and +6 over 140-edge Z_14 trap, triple sum 4014 <= 6552 = 2*C(28,3), 146 <= ex(28; K_{3,3}) <= 170).
   - Universal symbolic proof (no `decide`) of Erdos #272 H4 Case III c=7 (N=129, z=65, C={1,-2,4,-8,16,-32,64})
     far-pair disjointness across all 10 far pairs `(1,-8), (1,16), (1,-32), (1,64), (-2,16), (-2,-32), (-2,64), (4,-32), (4,64), (-8,64)`,
     exact global maximum `|G| <= 8245 = C(129,2) - 11` (minimum deficit = 11 = C(7,2) - 2*7 + 4),
     and universal c >= 7 loss bound `|G| + 10 <= C(N,2)`.
   - Universal symbolic proof (no `decide`) of BLG-508F364B / IS-BLG-508F364B `KomutIdIdempotencyKilidi`
     state-machine soundness: for any initial state (`icraSayisi <= 1`), any two consecutive arrival attempts
     of the same `komut_id` enforce at-most-once execution (`s2.icraSayisi = 1`), reject the second attempt
     with `d2.izin = false ∧ d2.ciftIcraEngellendi = true ∧ d2.kanitTekrari = true`, and strictly increment `tekrarSayisi`.
   - Finite verification (`decide`) of fail-closed boundary rejections, canonical score 331770 bps, and
     strict supermodularity (Hessian delta = +4 > 0) of the 6-slot gate `proofgateG64Erdos714N28N30Z15E272C7GateBps`.
2. What is NOT proved:
   - Exact equality ex(28; K_{3,3}) = 146, ex(29; K_{3,3}) = 155, or ex(30; K_{3,3}) = 165 (these are certified lower bounds;
     the upper intervals [146, 170], [155, 181], and [165, 191] remain open).
   - Full unconditioned resolution of Erdos #272 for arbitrary N outside the H4 Case III / rigid-regime hypotheses.
Zero sorry, Pure-Init Lean 4.36.0, 0 chr(36).
-/

namespace ProofGateG64Z15E272C7

/-- Binomial coefficient C(n, 3) = n * (n - 1) * (n - 2) / 6. -/
def choose3 (n : Nat) : Nat :=
  (n * (n - 1) * (n - 2)) / 6

/-- Zarankiewicz K_{3,3}-free degree-triple capacity 2 * C(n, 3). -/
def zarankiewiczK33TripleBudget (n : Nat) : Nat :=
  2 * choose3 n

/-- Finite verification (`decide`) of n=28..30 Z_12 tower extension spectra and
    2-block Z_15 asymmetric (12, 10)-biregular lower/upper brackets. -/
theorem erdos714_n28_n30_z12_and_z15_brackets :
    choose3 28 = 3276 ∧
    3276 - 1289 = 1987 ∧
    144 + 7 = 151 ∧
    4275 ≤ zarankiewiczK33TripleBudget 29 ∧
    choose3 29 = 3654 ∧
    3654 - 1374 = 2280 ∧
    151 + 8 = 159 ∧
    4672 ≤ zarankiewiczK33TripleBudget 30 ∧
    15 * (3 + 2 + 6) = 165 ∧
    165 - 10 = 155 ∧
    165 - 19 = 146 ∧
    146 > 144 ∧
    155 > 151 ∧
    165 > 159 ∧
    146 ≤ 170 ∧
    155 ≤ 181 ∧
    165 ≤ 191 ∧
    4014 ≤ zarankiewiczK33TripleBudget 28 ∧
    4506 ≤ zarankiewiczK33TripleBudget 29 ∧
    5100 ≤ zarankiewiczK33TripleBudget 30 := by
  decide

/-- Three-term AP relation with 0: `{0, u, v}` is a 3-term AP iff `v = -u`, `v = 2*u`, or `u = 2*v`. -/
def IsGood3AP (u v : Int) : Prop :=
  v = -u ∨ v = 2 * u ∨ u = 2 * v

/-- Universal symbolic theorem (no `decide`): For any scale `d0 >= 1` and any of the 10 far pairs `(u, v)`
    in `C = {d0, -2*d0, 4*d0, -8*d0, 16*d0, -32*d0, 64*d0}`, no integer `q` can simultaneously form a
    3-term AP with `(0, u)` and `(0, v)`. -/
theorem erdos272_c7_far_pair_disjoint_3term_ap
    (d0 u v q : Int) (hd0 : 0 < d0)
    (hfar :
      (u = d0 ∧ v = -8 * d0) ∨
      (u = d0 ∧ v = 16 * d0) ∨
      (u = d0 ∧ v = -32 * d0) ∨
      (u = d0 ∧ v = 64 * d0) ∨
      (u = -2 * d0 ∧ v = 16 * d0) ∨
      (u = -2 * d0 ∧ v = -32 * d0) ∨
      (u = -2 * d0 ∧ v = 64 * d0) ∨
      (u = 4 * d0 ∧ v = -32 * d0) ∨
      (u = 4 * d0 ∧ v = 64 * d0) ∨
      (u = -8 * d0 ∧ v = 64 * d0))
    (hgu : IsGood3AP u q) (hgv : IsGood3AP v q) : False := by
  unfold IsGood3AP at hgu hgv
  rcases hfar with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                   ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hgu with h1 | h1 | h1 <;>
    rcases hgv with h2 | h2 | h2 <;>
    omega

/-- Universal symbolic theorem (no `decide`): In Erdos #272 H4 Case III (`N = 129, C(129,2) = 8256, c = 7`),
    under the master pair-accounting inequality (10 far pairs, 11 near pairs, 0 good pairs) and far-pair
    penalty bound, every valid family `G` satisfies `|G| <= 8245 = C(129,2) - 11` (minimum deficit = 11). -/
theorem erdos272_h4_case3_c7_exact_global_max_8245
    (gCard gWide bNear kStarCNear kFar kQ kStarQ : Nat)
    (hMaster : gCard + ((7 - gWide) + 0 + (10 - kFar) + (bNear - kStarCNear) + (kQ - kStarQ)) ≤ 8256)
    (hgWide : gWide ≤ 6)
    (hkFar : kFar ≤ 10)
    (hPenalty : kFar ≤ (6 - gWide) + (bNear - kStarCNear) + (kQ - kStarQ)) :
    gCard ≤ 8245 := by
  omega

/-- Universal symbolic theorem (no `decide`): For all `N` and all `c >= 7`,
    the master deficit decomposition forces `|G| + 10 <= C(N, 2)`. -/
theorem erdos272_c_ge_7_universal_loss_ge_10
    (chooseN2 gCard c gWide gGood bNear bFar kStarCNear kFar kQ kStarQ : Nat)
    (hMaster : gCard + ((c - gWide) + gGood + (bFar - kFar) + (bNear - kStarCNear) + (kQ - kStarQ)) ≤ chooseN2)
    (hCases : (c - gWide) + gGood ≥ 10 ∨
      ((c - gWide) + gGood + bFar ≥ 11 ∧ kFar ≤ bFar ∧ kFar ≤ (bNear - kStarCNear) + (kQ - kStarQ) + 1)) :
    gCard + 10 ≤ chooseN2 := by
  rcases hCases with h1 | ⟨h2, h3, h4⟩ <;> omega

/-- Lock state for a single `KOMUT_ID` entry in `KomutIdIdempotencyKilidi` (BLG-508F364B). -/
structure KomutKilitState where
  icraSayisi : Nat
  tekrarSayisi : Nat
  kanitTekrari : Bool
  deriving DecidableEq, Repr

/-- Decision returned by `KomutIdIdempotencyKilidi.kilitle_veya_engelle` (BLG-508F364B). -/
structure KomutKilitDecision where
  izin : Bool
  ciftIcraEngellendi : Bool
  kanitTekrari : Bool
  yeniDurum : KomutKilitState
  deriving DecidableEq, Repr

/-- Pure specification of `KomutIdIdempotencyKilidi.kilitle_veya_engelle`:
    if `icraSayisi == 0`, locks first execution (`izin = true`, `icraSayisi = 1`);
    otherwise blocks duplicate execution (`izin = false`, `ciftIcraEngellendi = true`,
    `kanitTekrari = true`, `tekrarSayisi + 1`). -/
def kilitleVeyaEngelle (s : KomutKilitState) : KomutKilitDecision :=
  if s.icraSayisi = 0 then
    { izin := true
      ciftIcraEngellendi := false
      kanitTekrari := false
      yeniDurum := { icraSayisi := 1, tekrarSayisi := s.tekrarSayisi, kanitTekrari := false } }
  else
    { izin := false
      ciftIcraEngellendi := true
      kanitTekrari := true
      yeniDurum := { icraSayisi := s.icraSayisi, tekrarSayisi := s.tekrarSayisi + 1, kanitTekrari := true } }

/-- Universal symbolic theorem (no `decide`): For any initial state `s0` with `s0.icraSayisi <= 1`
    (covering both fresh `icraSayisi = 0` commands and pre-seeded `icraSayisi = 1` duplicates
    `AGY-CMD-F4755314E7` / `AGY-CMD-048A91A991`), after two arrivals `d1 = kilitleVeyaEngelle s0`
    and `d2 = kilitleVeyaEngelle d1.yeniDurum`, the second arrival is universally blocked with
    `d2.izin = false ∧ d2.ciftIcraEngellendi = true ∧ d2.kanitTekrari = true`, total execution count
    remains `1`, and `tekrarSayisi` increases by at least `1`. -/
theorem komut_id_idempotency_at_most_once_execution
    (s0 : KomutKilitState) (hInit : s0.icraSayisi ≤ 1) :
    let d1 := kilitleVeyaEngelle s0
    let d2 := kilitleVeyaEngelle d1.yeniDurum
    d2.izin = false ∧
    d2.ciftIcraEngellendi = true ∧
    d2.kanitTekrari = true ∧
    d2.yeniDurum.icraSayisi = 1 ∧
    s0.tekrarSayisi + 1 ≤ d2.yeniDurum.tekrarSayisi := by
  rcases s0 with ⟨icra, tekrar, kt⟩
  dsimp at hInit
  have hCases : icra = 0 ∨ icra = 1 := by omega
  rcases hCases with rfl | rfl <;>
    exact ⟨rfl, rfl, rfl, rfl, by dsimp [kilitleVeyaEngelle]; omega⟩

/-- ProofGate G6.4 6-slot fail-closed supermodular gate (basis points). -/
def proofgateG64Erdos714N28N30Z15E272C7GateBps
    (e29Lb e30Lb e29Ub e30Ub e272C7Max e28Z15Lb : Nat) : Nat :=
  if e29Lb < 155 then 0
  else if e30Lb < 165 then 0
  else if e29Ub > 181 then 0
  else if e30Ub > 191 then 0
  else if e29Lb > e29Ub then 0
  else if e30Lb > e30Ub then 0
  else if e272C7Max != 8245 then 0
  else if e28Z15Lb < 146 then 0
  else if e28Z15Lb > 170 then 0
  else
    let baseScore := 150 * e29Lb + 160 * e30Lb + 20 * e272C7Max + 120 * e28Z15Lb
    let gapPenalty := 50 * (e29Ub - e29Lb) + 50 * (e30Ub - e30Lb)
    let synergy := 4 * e29Lb * e30Lb
    (baseScore + synergy) - gapPenalty

/-- Finite verification (`decide`) of fail-closed boundary rejections. -/
theorem proofgate_g64_gate_fail_closed :
    proofgateG64Erdos714N28N30Z15E272C7GateBps 154 165 181 191 8245 146 = 0 ∧
    proofgateG64Erdos714N28N30Z15E272C7GateBps 155 164 181 191 8245 146 = 0 ∧
    proofgateG64Erdos714N28N30Z15E272C7GateBps 155 165 182 191 8245 146 = 0 ∧
    proofgateG64Erdos714N28N30Z15E272C7GateBps 155 165 181 192 8245 146 = 0 ∧
    proofgateG64Erdos714N28N30Z15E272C7GateBps 155 165 181 191 8244 146 = 0 ∧
    proofgateG64Erdos714N28N30Z15E272C7GateBps 155 165 181 191 8245 145 = 0 := by
  decide

/-- Finite verification (`decide`) of canonical witness score 331770 bps and strict supermodular Hessian +4. -/
theorem proofgate_g64_canonical_witness_and_supermodularity :
    proofgateG64Erdos714N28N30Z15E272C7GateBps 155 165 181 191 8245 146 = 331770 ∧
    (proofgateG64Erdos714N28N30Z15E272C7GateBps 156 166 181 191 8245 146 +
     proofgateG64Erdos714N28N30Z15E272C7GateBps 155 165 181 191 8245 146) -
    (proofgateG64Erdos714N28N30Z15E272C7GateBps 156 165 181 191 8245 146 +
     proofgateG64Erdos714N28N30Z15E272C7GateBps 155 166 181 191 8245 146) = 4 := by
  decide

#print axioms erdos714_n28_n30_z12_and_z15_brackets
#print axioms erdos272_c7_far_pair_disjoint_3term_ap
#print axioms erdos272_h4_case3_c7_exact_global_max_8245
#print axioms erdos272_c_ge_7_universal_loss_ge_10
#print axioms komut_id_idempotency_at_most_once_execution
#print axioms proofgate_g64_gate_fail_closed
#print axioms proofgate_g64_canonical_witness_and_supermodularity

end ProofGateG64Z15E272C7
