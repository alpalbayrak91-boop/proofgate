/-!
ProofGate-Live v2.4.0 OptCert Prefix-Min e-BH & Hardened 23-Route Unified Router Soundness
(Pure-Init Core Lean 4.36.0, 0 imports, 0 sorryAx, kernel-verified 25/25 substantive theorems).
-/

set_option autoImplicit false

namespace ProofGateLiveV24OptCertRouter

/-! ## Part 1: Optimal Certified Prefix-Min e-BH Algebra (arXiv:2611.01333v1) -/

def optCertN1 (x1 x2 x3 x4 : Nat) : Nat := x1 + x2 + x3 + x4
def optCertN2 (x2 x3 x4 : Nat) : Nat := 2 * x2 + x3 + x4
def optCertN3 (x3 x4 : Nat) : Nat := 3 * x3 + x4
def optCertN4 (x4 : Nat) : Nat := 4 * x4

def clipCap (cap v : Nat) : Nat := if v <= cap then v else cap
def natMax (a b : Nat) : Nat := if a <= b then b else a

def uebhMaxFrom3 (x3 x4 : Nat) : Nat := natMax (3 * x3) (4 * x4)
def uebhMaxFrom2 (x2 x3 x4 : Nat) : Nat := natMax (2 * x2) (uebhMaxFrom3 x3 x4)
def uebhMaxFrom1 (x1 x2 x3 x4 : Nat) : Nat := natMax x1 (uebhMaxFrom2 x2 x3 x4)

theorem t01_optcert_prefix_monotone_4
    (x1 x2 x3 x4 : Nat) (h12 : x2 <= x1) (h23 : x3 <= x2) (h34 : x4 <= x3) :
    optCertN4 x4 <= optCertN3 x3 x4 /\
    optCertN3 x3 x4 <= optCertN2 x2 x3 x4 /\
    optCertN2 x2 x3 x4 <= optCertN1 x1 x2 x3 x4 := by
  unfold optCertN1 optCertN2 optCertN3 optCertN4
  omega

theorem t02_optcert_step_diff_exact_4
    (x1 x2 x3 x4 : Nat) (h12 : x2 <= x1) (h23 : x3 <= x2) (h34 : x4 <= x3) :
    optCertN1 x1 x2 x3 x4 - optCertN2 x2 x3 x4 = x1 - x2 /\
    optCertN2 x2 x3 x4 - optCertN3 x3 x4 = 2 * (x2 - x3) /\
    optCertN3 x3 x4 - optCertN4 x4 = 3 * (x3 - x4) := by
  unfold optCertN1 optCertN2 optCertN3 optCertN4
  omega

theorem t03_optcert_unclipped_telescoping_exact_4
    (x1 x2 x3 x4 : Nat) (h12 : x2 <= x1) (h23 : x3 <= x2) (h34 : x4 <= x3) :
    let n1 := optCertN1 x1 x2 x3 x4
    let n2 := optCertN2 x2 x3 x4
    let n3 := optCertN3 x3 x4
    let n4 := optCertN4 x4
    12 * (n1 - n2) + 6 * (n2 - n3) + 4 * (n3 - n4) + 3 * n4 = 12 * x1 /\
    6 * (n2 - n3) + 4 * (n3 - n4) + 3 * n4 = 12 * x2 /\
    4 * (n3 - n4) + 3 * n4 = 12 * x3 /\
    3 * n4 = 12 * x4 := by
  dsimp only
  unfold optCertN1 optCertN2 optCertN3 optCertN4
  omega

theorem t04_clip_monotone_and_nonexpansive
    (cap a b : Nat) (hab : b <= a) :
    clipCap cap b <= clipCap cap a /\
    clipCap cap a - clipCap cap b <= a - b := by
  unfold clipCap
  split <;> split <;> omega

theorem t05_optcert_clipped_conditional_certificate_4
    (cap x1 x2 x3 x4 : Nat) (h12 : x2 <= x1) (h23 : x3 <= x2) (h34 : x4 <= x3) :
    let g1 := clipCap cap (optCertN1 x1 x2 x3 x4)
    let g2 := clipCap cap (optCertN2 x2 x3 x4)
    let g3 := clipCap cap (optCertN3 x3 x4)
    let g4 := clipCap cap (optCertN4 x4)
    12 * (g1 - g2) + 6 * (g2 - g3) + 4 * (g3 - g4) + 3 * g4 <= 12 * x1 /\
    6 * (g2 - g3) + 4 * (g3 - g4) + 3 * g4 <= 12 * x2 /\
    4 * (g3 - g4) + 3 * g4 <= 12 * x3 /\
    3 * g4 <= 12 * x4 := by
  dsimp only
  have ⟨hm34, hm23, hm12⟩ := t01_optcert_prefix_monotone_4 x1 x2 x3 x4 h12 h23 h34
  have ⟨_, hd12⟩ := t04_clip_monotone_and_nonexpansive cap (optCertN1 x1 x2 x3 x4) (optCertN2 x2 x3 x4) hm12
  have ⟨_, hd23⟩ := t04_clip_monotone_and_nonexpansive cap (optCertN2 x2 x3 x4) (optCertN3 x3 x4) hm23
  have ⟨_, hd34⟩ := t04_clip_monotone_and_nonexpansive cap (optCertN3 x3 x4) (optCertN4 x4) hm34
  have hg4 : clipCap cap (optCertN4 x4) <= optCertN4 x4 := by
    unfold clipCap; split <;> omega
  have ⟨ht1, ht2, ht3, ht4⟩ := t03_optcert_unclipped_telescoping_exact_4 x1 x2 x3 x4 h12 h23 h34
  omega

theorem t06_optcert_pointwise_dominates_uebh_4
    (x1 x2 x3 x4 : Nat) (h12 : x2 <= x1) (h23 : x3 <= x2) (h34 : x4 <= x3) :
    uebhMaxFrom1 x1 x2 x3 x4 <= optCertN1 x1 x2 x3 x4 /\
    uebhMaxFrom2 x2 x3 x4 <= optCertN2 x2 x3 x4 /\
    uebhMaxFrom3 x3 x4 <= optCertN3 x3 x4 := by
  have h3 : uebhMaxFrom3 x3 x4 <= optCertN3 x3 x4 := by
    unfold uebhMaxFrom3 natMax optCertN3
    split <;> omega
  have h2 : uebhMaxFrom2 x2 x3 x4 <= optCertN2 x2 x3 x4 := by
    unfold uebhMaxFrom2 natMax
    split
    · unfold optCertN2 optCertN3 at *; omega
    · unfold optCertN2; omega
  have h1 : uebhMaxFrom1 x1 x2 x3 x4 <= optCertN1 x1 x2 x3 x4 := by
    unfold uebhMaxFrom1 natMax
    split
    · unfold optCertN1 optCertN2 at *; omega
    · unfold optCertN1; omega
  exact ⟨h1, h2, h3⟩

theorem t07_witness_5321_scaled_strict_dominance
    (s : Nat) (hs : 1 <= s) :
    let x1 := 5 * s
    let x2 := 3 * s
    let x3 := 2 * s
    let x4 := s
    let thr := 8 * s
    uebhMaxFrom1 x1 x2 x3 x4 < thr /\
    thr <= optCertN1 x1 x2 x3 x4 /\
    thr <= optCertN2 x2 x3 x4 /\
    clipCap thr (optCertN1 x1 x2 x3 x4) = thr /\
    clipCap thr (optCertN2 x2 x3 x4) = thr := by
  dsimp only
  have hm3 : uebhMaxFrom3 (2 * s) s < 8 * s := by
    unfold uebhMaxFrom3 natMax; split <;> omega
  have hm2 : uebhMaxFrom2 (3 * s) (2 * s) s < 8 * s := by
    unfold uebhMaxFrom2 natMax; split <;> omega
  have hm1 : uebhMaxFrom1 (5 * s) (3 * s) (2 * s) s < 8 * s := by
    unfold uebhMaxFrom1 natMax; split <;> omega
  have hc1 : clipCap (8 * s) (optCertN1 (5 * s) (3 * s) (2 * s) s) = 8 * s := by
    unfold clipCap optCertN1; split <;> omega
  have hc2 : clipCap (8 * s) (optCertN2 (3 * s) (2 * s) s) = 8 * s := by
    unfold clipCap optCertN2; split <;> omega
  refine ⟨hm1, ?_, ?_, hc1, hc2⟩
  · unfold optCertN1; omega
  · unfold optCertN2; omega

/-! ## Part 2: ProofGate-Live v2.4.0 23-Route Hardened Dispatcher (PGLIVE-V24-D1..D6) -/

inductive HttpMethod where
  | GET | POST | PUT | DELETE

def isGetMethod : HttpMethod -> Bool
  | .GET => true
  | _ => false

def isPostMethod : HttpMethod -> Bool
  | .POST => true
  | _ => false

inductive UnifiedRouteV24 where
  | unifiedHealth | rootHealth | rootHealthz
  | briarHealth | briarRules | briarAudit | briarSarif | briarCheck | briarCheckHealth | briarCheckRules
  | ohsfHealth | ohsfRules | ohsfAudit | ohsfSarif | ohsfFieldBench
  | g85Health | g85Rules | g85Audit | g85Sarif | g85Bench
  | optcertHealth | optcertRules | optcertAudit | optcertSarif | optcertBench
  | unknown

def isGetRouteV24 : UnifiedRouteV24 -> Bool
  | .unifiedHealth | .rootHealth | .rootHealthz
  | .briarHealth | .briarRules | .briarCheckHealth | .briarCheckRules
  | .ohsfHealth | .ohsfRules
  | .g85Health | .g85Rules
  | .optcertHealth | .optcertRules => true
  | _ => false

def isPostRouteV24 : UnifiedRouteV24 -> Bool
  | .briarAudit | .briarSarif | .briarCheck
  | .ohsfAudit | .ohsfSarif | .ohsfFieldBench
  | .g85Audit | .g85Sarif | .g85Bench
  | .optcertAudit | .optcertSarif | .optcertBench => true
  | _ => false

def requiresNonVacuousSchema : UnifiedRouteV24 -> Bool
  | .g85Audit | .g85Sarif | .optcertAudit | .optcertSarif => true
  | _ => false

def dispatchStatusV24
    (m : HttpMethod) (r : UnifiedRouteV24)
    (uriZeroChr36 noDupSecHdr withinBodyCap clMatchesBody isJson bodyZeroChr36 strictJson : Bool)
    (validFormat validBoolFlags nonVacuous safeUri failOnFindings verdictAccept : Bool) : Nat :=
  match uriZeroChr36 with
  | false => 422
  | true =>
    match noDupSecHdr with
    | false => 400
    | true =>
      match isGetRouteV24 r with
      | true =>
        match isGetMethod m with
        | true => 200
        | false => 405
      | false =>
        match isPostRouteV24 r with
        | false => 404
        | true =>
          match isPostMethod m with
          | false => 405
          | true =>
            match withinBodyCap with
            | false => 413
            | true =>
              match clMatchesBody with
              | false => 400
              | true =>
                match isJson with
                | false => 415
                | true =>
                  match bodyZeroChr36 with
                  | false => 422
                  | true =>
                    match strictJson with
                    | false => 422
                    | true =>
                      match validFormat && validBoolFlags with
                      | false => 422
                      | true =>
                        match requiresNonVacuousSchema r && !nonVacuous with
                        | true => 422
                        | false =>
                          match safeUri with
                          | false => 422
                          | true =>
                            match failOnFindings, verdictAccept with
                            | true, false => 422
                            | _, _ => 200

theorem t08_v24_get_post_routes_disjoint (r : UnifiedRouteV24) :
    !(isGetRouteV24 r && isPostRouteV24 r) = true := by
  cases r <;> rfl

theorem t09_d1_uri_chr36_pregates_all_routes_and_methods
    (m : HttpMethod) (r : UnifiedRouteV24)
    (d wb cl j bc sj vf vb nv su ff va : Bool) :
    dispatchStatusV24 m r false d wb cl j bc sj vf vb nv su ff va = 422 := by
  cases m <;> cases r <;> rfl

theorem t10_d4_duplicate_sec_header_rejected_400
    (m : HttpMethod) (r : UnifiedRouteV24)
    (wb cl j bc sj vf vb nv su ff va : Bool) :
    dispatchStatusV24 m r true false wb cl j bc sj vf vb nv su ff va = 400 := by
  cases m <;> cases r <;> rfl

theorem t11_d4_content_length_mismatch_rejected_400
    (j bc sj vf vb nv su ff va : Bool) :
    dispatchStatusV24 .POST .optcertAudit true true true false j bc sj vf vb nv su ff va = 400 /\
    dispatchStatusV24 .POST .g85Audit true true true false j bc sj vf vb nv su ff va = 400 := by
  exact ⟨rfl, rfl⟩

theorem t12_d2_vacuous_g85_and_optcert_rejected_422
    (su ff va : Bool) :
    dispatchStatusV24 .POST .g85Audit true true true true true true true true true false su ff va = 422 /\
    dispatchStatusV24 .POST .optcertAudit true true true true true true true true true false su ff va = 422 := by
  exact ⟨rfl, rfl⟩

theorem t13_d3_invalid_bool_flag_blocks_200_bypass
    (r : UnifiedRouteV24) (hr : isPostRouteV24 r = true)
    (vf nv su ff va : Bool) :
    dispatchStatusV24 .POST r true true true true true true true vf false nv su ff va = 422 := by
  cases r <;> simp only [isPostRouteV24] at hr
  all_goals try contradiction
  all_goals
    unfold dispatchStatusV24 isGetRouteV24 isPostRouteV24 isPostMethod
    cases vf <;> rfl

theorem t14_d5_unsupported_format_rejected_422
    (r : UnifiedRouteV24) (hr : isPostRouteV24 r = true)
    (vb nv su ff va : Bool) :
    dispatchStatusV24 .POST r true true true true true true true false vb nv su ff va = 422 := by
  cases r <;> simp only [isPostRouteV24] at hr
  all_goals try contradiction
  all_goals
    unfold dispatchStatusV24 isGetRouteV24 isPostRouteV24 isPostMethod
    rfl

theorem t15_post_200_impossible_on_reject_when_fail_on_findings
    (uriC dupH wb clOk js bC sJ vF vB nV sU : Bool)
    (h200 : dispatchStatusV24 .POST .g85Audit uriC dupH wb clOk js bC sJ vF vB nV sU true false = 200) :
    False := by
  cases uriC
  · simp [dispatchStatusV24] at h200
  · cases dupH
    · simp [dispatchStatusV24] at h200
    · cases wb
      · simp [dispatchStatusV24, isGetRouteV24, isPostRouteV24, isPostMethod] at h200
      · cases clOk
        · simp [dispatchStatusV24, isGetRouteV24, isPostRouteV24, isPostMethod] at h200
        · cases js
          · simp [dispatchStatusV24, isGetRouteV24, isPostRouteV24, isPostMethod] at h200
          · cases bC
            · simp [dispatchStatusV24, isGetRouteV24, isPostRouteV24, isPostMethod] at h200
            · cases sJ
              · simp [dispatchStatusV24, isGetRouteV24, isPostRouteV24, isPostMethod] at h200
              · cases vF
                · simp [dispatchStatusV24, isGetRouteV24, isPostRouteV24, isPostMethod] at h200
                · cases vB
                  · simp [dispatchStatusV24, isGetRouteV24, isPostRouteV24, isPostMethod] at h200
                  · cases nV
                    · simp [dispatchStatusV24, isGetRouteV24, isPostRouteV24, isPostMethod, requiresNonVacuousSchema] at h200
                    · cases sU <;>
                      simp [dispatchStatusV24, isGetRouteV24, isPostRouteV24, isPostMethod, requiresNonVacuousSchema] at h200

theorem t16_optcert_routes_method_safety
    (wb cl j bc sj vf vb nv su ff va : Bool) :
    dispatchStatusV24 .POST .optcertHealth true true wb cl j bc sj vf vb nv su ff va = 405 /\
    dispatchStatusV24 .POST .optcertRules true true wb cl j bc sj vf vb nv su ff va = 405 /\
    dispatchStatusV24 .GET .optcertAudit true true wb cl j bc sj vf vb nv su ff va = 405 /\
    dispatchStatusV24 .GET .optcertSarif true true wb cl j bc sj vf vb nv su ff va = 405 /\
    dispatchStatusV24 .GET .optcertBench true true wb cl j bc sj vf vb nv su ff va = 405 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## Part 3: 6-Ring Pure-AST Supermodular Gate & 5-Leaf RFC 6962 Separation -/

def inBox100 (r : Int) : Bool := decide (0 <= r) && decide (r <= 100)
def inPass60 (r : Int) : Bool := decide (60 <= r)

def optcertGateCore (r1 r2 r3 r4 r5 r6 : Int) : Int :=
  let d1 := r1 - 60
  let d2 := r2 - 60
  let d3 := r3 - 60
  let d4 := r4 - 60
  let d5 := r5 - 60
  let d6 := r6 - 60
  (d1 + d2 + d3 + d4 + d5 + d6) * 195 +
    2 * (d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d6 + d6 * d1) +
    6500

def optcertGateBps (r1 r2 r3 r4 r5 r6 : Int) : Int :=
  match inBox100 r1 && inBox100 r2 && inBox100 r3 && inBox100 r4 && inBox100 r5 && inBox100 r6 with
  | false => -35000
  | true =>
    match inPass60 r1 && inPass60 r2 && inPass60 r3 && inPass60 r4 && inPass60 r5 && inPass60 r6 with
    | false => -29000
    | true => optcertGateCore r1 r2 r3 r4 r5 r6

def rfc6962LeafBytes (b : List Nat) : List Nat := 0 :: b
def rfc6962NodeBytes (b : List Nat) : List Nat := 1 :: b

theorem t17_gate_out_of_range_returns_neg35000
    (r1 r2 r3 r4 r5 r6 : Int) (hout : r1 < 0 \/ r1 > 100) :
    optcertGateBps r1 r2 r3 r4 r5 r6 = -35000 := by
  have hb1 : inBox100 r1 = false := by
    unfold inBox100
    rcases hout with hlt | hgt
    · have h0 : decide (0 <= r1) = false := decide_eq_false (by omega)
      rw [h0]; rfl
    · have h1 : decide (r1 <= 100) = false := decide_eq_false (by omega)
      rw [h1]; cases decide (0 <= r1) <;> rfl
  unfold optcertGateBps
  rw [hb1]
  rfl

theorem t18_gate_ring_below_60_vetoes_neg29000
    (r1 r2 r3 r4 r5 r6 : Int)
    (hb1 : 0 <= r1 /\ r1 < 60)
    (hb2 : 0 <= r2 /\ r2 <= 100) (hb3 : 0 <= r3 /\ r3 <= 100)
    (hb4 : 0 <= r4 /\ r4 <= 100) (hb5 : 0 <= r5 /\ r5 <= 100)
    (hb6 : 0 <= r6 /\ r6 <= 100) :
    optcertGateBps r1 r2 r3 r4 r5 r6 = -29000 := by
  have hi1 : inBox100 r1 = true := by unfold inBox100; simp [hb1.1, show r1 <= 100 by omega]
  have hi2 : inBox100 r2 = true := by unfold inBox100; simp [hb2.1, hb2.2]
  have hi3 : inBox100 r3 = true := by unfold inBox100; simp [hb3.1, hb3.2]
  have hi4 : inBox100 r4 = true := by unfold inBox100; simp [hb4.1, hb4.2]
  have hi5 : inBox100 r5 = true := by unfold inBox100; simp [hb5.1, hb5.2]
  have hi6 : inBox100 r6 = true := by unfold inBox100; simp [hb6.1, hb6.2]
  have hp1 : inPass60 r1 = false := by unfold inPass60; exact decide_eq_false (by omega)
  unfold optcertGateBps
  rw [hi1, hi2, hi3, hi4, hi5, hi6, hp1]
  rfl

theorem t18b_gate_eq_core_in_pass_box
    (r1 r2 r3 r4 r5 r6 : Int)
    (h1 : 60 <= r1 /\ r1 <= 100) (h2 : 60 <= r2 /\ r2 <= 100)
    (h3 : 60 <= r3 /\ r3 <= 100) (h4 : 60 <= r4 /\ r4 <= 100)
    (h5 : 60 <= r5 /\ r5 <= 100) (h6 : 60 <= r6 /\ r6 <= 100) :
    optcertGateBps r1 r2 r3 r4 r5 r6 = optcertGateCore r1 r2 r3 r4 r5 r6 := by
  have hi1 : inBox100 r1 = true := by unfold inBox100; simp [show 0 <= r1 by omega, h1.2]
  have hi2 : inBox100 r2 = true := by unfold inBox100; simp [show 0 <= r2 by omega, h2.2]
  have hi3 : inBox100 r3 = true := by unfold inBox100; simp [show 0 <= r3 by omega, h3.2]
  have hi4 : inBox100 r4 = true := by unfold inBox100; simp [show 0 <= r4 by omega, h4.2]
  have hi5 : inBox100 r5 = true := by unfold inBox100; simp [show 0 <= r5 by omega, h5.2]
  have hi6 : inBox100 r6 = true := by unfold inBox100; simp [show 0 <= r6 by omega, h6.2]
  have hp1 : inPass60 r1 = true := by unfold inPass60; simp [h1.1]
  have hp2 : inPass60 r2 = true := by unfold inPass60; simp [h2.1]
  have hp3 : inPass60 r3 = true := by unfold inPass60; simp [h3.1]
  have hp4 : inPass60 r4 = true := by unfold inPass60; simp [h4.1]
  have hp5 : inPass60 r5 = true := by unfold inPass60; simp [h5.1]
  have hp6 : inPass60 r6 = true := by unfold inPass60; simp [h6.1]
  unfold optcertGateBps
  rw [hi1, hi2, hi3, hi4, hi5, hi6, hp1, hp2, hp3, hp4, hp5, hp6]
  rfl

theorem t19_gate_cliff_separation_ge_35500
    (v1 r2 r3 r4 r5 r6 p1 p2 p3 p4 p5 p6 : Int)
    (hv1 : 0 <= v1 /\ v1 < 60)
    (hr2 : 0 <= r2 /\ r2 <= 100) (hr3 : 0 <= r3 /\ r3 <= 100)
    (hr4 : 0 <= r4 /\ r4 <= 100) (hr5 : 0 <= r5 /\ r5 <= 100)
    (hr6 : 0 <= r6 /\ r6 <= 100)
    (hp1 : 60 <= p1 /\ p1 <= 100) (hp2 : 60 <= p2 /\ p2 <= 100)
    (hp3 : 60 <= p3 /\ p3 <= 100) (hp4 : 60 <= p4 /\ p4 <= 100)
    (hp5 : 60 <= p5 /\ p5 <= 100) (hp6 : 60 <= p6 /\ p6 <= 100) :
    optcertGateBps p1 p2 p3 p4 p5 p6 - optcertGateBps v1 r2 r3 r4 r5 r6 >= 35500 := by
  rw [t18b_gate_eq_core_in_pass_box p1 p2 p3 p4 p5 p6 hp1 hp2 hp3 hp4 hp5 hp6]
  rw [t18_gate_ring_below_60_vetoes_neg29000 v1 r2 r3 r4 r5 r6 hv1 hr2 hr3 hr4 hr5 hr6]
  unfold optcertGateCore
  dsimp only
  have hp12 : 0 <= (p1 - 60) * (p2 - 60) := Int.mul_nonneg (by omega) (by omega)
  have hp23 : 0 <= (p2 - 60) * (p3 - 60) := Int.mul_nonneg (by omega) (by omega)
  have hp34 : 0 <= (p3 - 60) * (p4 - 60) := Int.mul_nonneg (by omega) (by omega)
  have hp45 : 0 <= (p4 - 60) * (p5 - 60) := Int.mul_nonneg (by omega) (by omega)
  have hp56 : 0 <= (p5 - 60) * (p6 - 60) := Int.mul_nonneg (by omega) (by omega)
  have hp61 : 0 <= (p6 - 60) * (p1 - 60) := Int.mul_nonneg (by omega) (by omega)
  omega

theorem t20_gate_lock80_floor_34700
    (r1 r2 r3 r4 r5 r6 : Int)
    (h1 : 80 <= r1 /\ r1 <= 100) (h2 : 80 <= r2 /\ r2 <= 100)
    (h3 : 80 <= r3 /\ r3 <= 100) (h4 : 80 <= r4 /\ r4 <= 100)
    (h5 : 80 <= r5 /\ r5 <= 100) (h6 : 80 <= r6 /\ r6 <= 100) :
    34700 <= optcertGateBps r1 r2 r3 r4 r5 r6 /\
    optcertGateBps 80 80 80 80 80 80 = 34700 := by
  constructor
  · rw [t18b_gate_eq_core_in_pass_box r1 r2 r3 r4 r5 r6 ⟨by omega, h1.2⟩ ⟨by omega, h2.2⟩ ⟨by omega, h3.2⟩ ⟨by omega, h4.2⟩ ⟨by omega, h5.2⟩ ⟨by omega, h6.2⟩]
    unfold optcertGateCore; dsimp only
    have hd1 : 20 <= r1 - 60 := by omega
    have hd2 : 20 <= r2 - 60 := by omega
    have hd3 : 20 <= r3 - 60 := by omega
    have hd4 : 20 <= r4 - 60 := by omega
    have hd5 : 20 <= r5 - 60 := by omega
    have hd6 : 20 <= r6 - 60 := by omega
    have hp12 : 400 <= (r1 - 60) * (r2 - 60) := Int.mul_le_mul hd1 hd2 (by decide) (by omega)
    have hp23 : 400 <= (r2 - 60) * (r3 - 60) := Int.mul_le_mul hd2 hd3 (by decide) (by omega)
    have hp34 : 400 <= (r3 - 60) * (r4 - 60) := Int.mul_le_mul hd3 hd4 (by decide) (by omega)
    have hp45 : 400 <= (r4 - 60) * (r5 - 60) := Int.mul_le_mul hd4 hd5 (by decide) (by omega)
    have hp56 : 400 <= (r5 - 60) * (r6 - 60) := Int.mul_le_mul hd5 hd6 (by decide) (by omega)
    have hp61 : 400 <= (r6 - 60) * (r1 - 60) := Int.mul_le_mul hd6 hd1 (by decide) (by omega)
    omega
  · decide

theorem t21_gate_max_ceiling_72500
    (r1 r2 r3 r4 r5 r6 : Int)
    (h1 : 60 <= r1 /\ r1 <= 100) (h2 : 60 <= r2 /\ r2 <= 100)
    (h3 : 60 <= r3 /\ r3 <= 100) (h4 : 60 <= r4 /\ r4 <= 100)
    (h5 : 60 <= r5 /\ r5 <= 100) (h6 : 60 <= r6 /\ r6 <= 100) :
    optcertGateBps r1 r2 r3 r4 r5 r6 <= 72500 /\
    optcertGateBps 100 100 100 100 100 100 = 72500 := by
  constructor
  · rw [t18b_gate_eq_core_in_pass_box r1 r2 r3 r4 r5 r6 h1 h2 h3 h4 h5 h6]
    unfold optcertGateCore; dsimp only
    have hu1 : r1 - 60 <= 40 := by omega
    have hu2 : r2 - 60 <= 40 := by omega
    have hu3 : r3 - 60 <= 40 := by omega
    have hu4 : r4 - 60 <= 40 := by omega
    have hu5 : r5 - 60 <= 40 := by omega
    have hu6 : r6 - 60 <= 40 := by omega
    have hp12 : (r1 - 60) * (r2 - 60) <= 1600 := Int.mul_le_mul hu1 hu2 (by omega) (by decide)
    have hp23 : (r2 - 60) * (r3 - 60) <= 1600 := Int.mul_le_mul hu2 hu3 (by omega) (by decide)
    have hp34 : (r3 - 60) * (r4 - 60) <= 1600 := Int.mul_le_mul hu3 hu4 (by omega) (by decide)
    have hp45 : (r4 - 60) * (r5 - 60) <= 1600 := Int.mul_le_mul hu4 hu5 (by omega) (by decide)
    have hp56 : (r5 - 60) * (r6 - 60) <= 1600 := Int.mul_le_mul hu5 hu6 (by omega) (by decide)
    have hp61 : (r6 - 60) * (r1 - 60) <= 1600 := Int.mul_le_mul hu6 hu1 (by omega) (by decide)
    omega
  · decide

theorem t22_gate_strict_unit_step_ge_195
    (r1 r2 r3 r4 r5 r6 : Int)
    (h1 : 60 <= r1 /\ r1 <= 99) (h2 : 60 <= r2 /\ r2 <= 100)
    (h3 : 60 <= r3 /\ r3 <= 100) (h4 : 60 <= r4 /\ r4 <= 100)
    (h5 : 60 <= r5 /\ r5 <= 100) (h6 : 60 <= r6 /\ r6 <= 100) :
    optcertGateBps (r1 + 1) r2 r3 r4 r5 r6 - optcertGateBps r1 r2 r3 r4 r5 r6 >= 195 := by
  rw [t18b_gate_eq_core_in_pass_box (r1 + 1) r2 r3 r4 r5 r6 ⟨by omega, by omega⟩ h2 h3 h4 h5 h6]
  rw [t18b_gate_eq_core_in_pass_box r1 r2 r3 r4 r5 r6 ⟨h1.1, by omega⟩ h2 h3 h4 h5 h6]
  unfold optcertGateCore; dsimp only
  have hm2 : (r1 + 1 - 60) * (r2 - 60) = (r1 - 60) * (r2 - 60) + (r2 - 60) := by
    have h1eq : r1 + 1 - 60 = (r1 - 60) + 1 := by omega
    rw [h1eq, Int.add_mul, Int.one_mul]
  have hm6 : (r6 - 60) * (r1 + 1 - 60) = (r6 - 60) * (r1 - 60) + (r6 - 60) := by
    have h1eq : r1 + 1 - 60 = (r1 - 60) + 1 := by omega
    rw [h1eq, Int.mul_add, Int.mul_one]
  omega

theorem t23_gate_cyclic_mixed_hessian_exact_2
    (r1 r2 r3 r4 r5 r6 : Int)
    (h1 : 60 <= r1 /\ r1 <= 99) (h2 : 60 <= r2 /\ r2 <= 99)
    (h3 : 60 <= r3 /\ r3 <= 100) (h4 : 60 <= r4 /\ r4 <= 100)
    (h5 : 60 <= r5 /\ r5 <= 100) (h6 : 60 <= r6 /\ r6 <= 100) :
    optcertGateBps (r1 + 1) (r2 + 1) r3 r4 r5 r6 -
      optcertGateBps (r1 + 1) r2 r3 r4 r5 r6 -
      optcertGateBps r1 (r2 + 1) r3 r4 r5 r6 +
      optcertGateBps r1 r2 r3 r4 r5 r6 = 2 := by
  rw [t18b_gate_eq_core_in_pass_box (r1 + 1) (r2 + 1) r3 r4 r5 r6 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h3 h4 h5 h6]
  rw [t18b_gate_eq_core_in_pass_box (r1 + 1) r2 r3 r4 r5 r6 ⟨by omega, by omega⟩ ⟨h2.1, by omega⟩ h3 h4 h5 h6]
  rw [t18b_gate_eq_core_in_pass_box r1 (r2 + 1) r3 r4 r5 r6 ⟨h1.1, by omega⟩ ⟨by omega, by omega⟩ h3 h4 h5 h6]
  rw [t18b_gate_eq_core_in_pass_box r1 r2 r3 r4 r5 r6 ⟨h1.1, by omega⟩ ⟨h2.1, by omega⟩ h3 h4 h5 h6]
  unfold optcertGateCore; dsimp only
  have hp11 : (r1 + 1 - 60) * (r2 + 1 - 60) = (r1 - 60) * (r2 - 60) + (r1 - 60) + (r2 - 60) + 1 := by
    have h1eq : r1 + 1 - 60 = (r1 - 60) + 1 := by omega
    have h2eq : r2 + 1 - 60 = (r2 - 60) + 1 := by omega
    rw [h1eq, h2eq, Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_one]
    omega
  have hp10 : (r1 + 1 - 60) * (r2 - 60) = (r1 - 60) * (r2 - 60) + (r2 - 60) := by
    have h1eq : r1 + 1 - 60 = (r1 - 60) + 1 := by omega
    rw [h1eq, Int.add_mul, Int.one_mul]
  have hp01 : (r1 - 60) * (r2 + 1 - 60) = (r1 - 60) * (r2 - 60) + (r1 - 60) := by
    have h2eq : r2 + 1 - 60 = (r2 - 60) + 1 := by omega
    rw [h2eq, Int.mul_add, Int.mul_one]
  have hp23 : (r2 + 1 - 60) * (r3 - 60) = (r2 - 60) * (r3 - 60) + (r3 - 60) := by
    have h2eq : r2 + 1 - 60 = (r2 - 60) + 1 := by omega
    rw [h2eq, Int.add_mul, Int.one_mul]
  have hp61 : (r6 - 60) * (r1 + 1 - 60) = (r6 - 60) * (r1 - 60) + (r6 - 60) := by
    have h1eq : r1 + 1 - 60 = (r1 - 60) + 1 := by omega
    rw [h1eq, Int.mul_add, Int.mul_one]
  omega

theorem t24_rfc6962_leaf_node_domain_disjoint (leafPayload nodePayload : List Nat) :
    rfc6962LeafBytes leafPayload ≠ rfc6962NodeBytes nodePayload := by
  unfold rfc6962LeafBytes rfc6962NodeBytes
  intro h
  injection h with hhead _
  contradiction

#print axioms t01_optcert_prefix_monotone_4
#print axioms t02_optcert_step_diff_exact_4
#print axioms t03_optcert_unclipped_telescoping_exact_4
#print axioms t04_clip_monotone_and_nonexpansive
#print axioms t05_optcert_clipped_conditional_certificate_4
#print axioms t06_optcert_pointwise_dominates_uebh_4
#print axioms t07_witness_5321_scaled_strict_dominance
#print axioms t08_v24_get_post_routes_disjoint
#print axioms t09_d1_uri_chr36_pregates_all_routes_and_methods
#print axioms t10_d4_duplicate_sec_header_rejected_400
#print axioms t11_d4_content_length_mismatch_rejected_400
#print axioms t12_d2_vacuous_g85_and_optcert_rejected_422
#print axioms t13_d3_invalid_bool_flag_blocks_200_bypass
#print axioms t14_d5_unsupported_format_rejected_422
#print axioms t15_post_200_impossible_on_reject_when_fail_on_findings
#print axioms t16_optcert_routes_method_safety
#print axioms t17_gate_out_of_range_returns_neg35000
#print axioms t18_gate_ring_below_60_vetoes_neg29000
#print axioms t18b_gate_eq_core_in_pass_box
#print axioms t19_gate_cliff_separation_ge_35500
#print axioms t20_gate_lock80_floor_34700
#print axioms t21_gate_max_ceiling_72500
#print axioms t22_gate_strict_unit_step_ge_195
#print axioms t23_gate_cyclic_mixed_hessian_exact_2
#print axioms t24_rfc6962_leaf_node_domain_disjoint

end ProofGateLiveV24OptCertRouter
