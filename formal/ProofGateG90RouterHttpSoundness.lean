/-
ProofGate G90 HTTP/ASGI Router Fail-Closed Admission Soundness (Lean 4.36.0)
SPDX-License-Identifier: MIT
Zero sorryAx, zero Classical.choice, zero Quot.sound.
-/

namespace ProofGateG90Router

def maxBodyBytes : Nat := 524288
def scoreMinBps : Int := 7000

inductive RouteKind where
  | auditJson
  | auditSarif
  | health
  | rules
  | benchmark
  | unknown
  deriving DecidableEq, Repr

inductive HttpMethod where
  | get
  | post
  | other
  deriving DecidableEq, Repr

structure RequestProfile where
  route : RouteKind
  method : HttpMethod
  bodyBytes : Nat
  isJsonContentType : Bool
  schemaValid : Bool
  deriving DecidableEq, Repr

def admitG90Request (req : RequestProfile) : Nat :=
  match req.route with
  | RouteKind.unknown => 404
  | RouteKind.health => if req.method == HttpMethod.get then 200 else 405
  | RouteKind.rules => if req.method == HttpMethod.get then 200 else 405
  | RouteKind.benchmark => if req.method == HttpMethod.get then 200 else 405
  | RouteKind.auditJson =>
      if req.method != HttpMethod.post then 405
      else if req.bodyBytes > maxBodyBytes then 413
      else if !req.isJsonContentType then 415
      else if !req.schemaValid then 400
      else 200
  | RouteKind.auditSarif =>
      if req.method != HttpMethod.post then 405
      else if req.bodyBytes > maxBodyBytes then 413
      else if !req.isJsonContentType then 415
      else if !req.schemaValid then 400
      else 200

def isCertified (gateScoreBps : Int) : Bool :=
  decide (gateScoreBps >= scoreMinBps)

def sarifErrorCount (gateScoreBps : Int) : Nat :=
  if isCertified gateScoreBps then 0 else 1

theorem unknown_route_always_404 (req : RequestProfile)
    (h : req.route = RouteKind.unknown) :
    admitG90Request req = 404 := by
  simp [admitG90Request, h]

theorem health_get_is_200 (req : RequestProfile)
    (hr : req.route = RouteKind.health) (hm : req.method = HttpMethod.get) :
    admitG90Request req = 200 := by
  simp [admitG90Request, hr, hm]

theorem health_non_get_is_405 (req : RequestProfile)
    (hr : req.route = RouteKind.health) (hm : req.method ≠ HttpMethod.get) :
    admitG90Request req = 405 := by
  cases h : req.method <;> simp_all [admitG90Request]

theorem audit_json_non_post_is_405 (req : RequestProfile)
    (hr : req.route = RouteKind.auditJson) (hm : req.method ≠ HttpMethod.post) :
    admitG90Request req = 405 := by
  cases h : req.method <;> simp_all [admitG90Request]

theorem audit_json_oversize_is_413 (req : RequestProfile)
    (hr : req.route = RouteKind.auditJson) (hm : req.method = HttpMethod.post)
    (hb : req.bodyBytes > maxBodyBytes) :
    admitG90Request req = 413 := by
  simp [admitG90Request, hr, hm, hb]

theorem audit_sarif_oversize_is_413 (req : RequestProfile)
    (hr : req.route = RouteKind.auditSarif) (hm : req.method = HttpMethod.post)
    (hb : req.bodyBytes > maxBodyBytes) :
    admitG90Request req = 413 := by
  simp [admitG90Request, hr, hm, hb]

theorem audit_json_bad_ctype_is_415 (req : RequestProfile)
    (hr : req.route = RouteKind.auditJson) (hm : req.method = HttpMethod.post)
    (hb : ¬ (req.bodyBytes > maxBodyBytes)) (hc : req.isJsonContentType = false) :
    admitG90Request req = 415 := by
  simp [admitG90Request, hr, hm, hb, hc]

theorem audit_json_invalid_schema_is_400 (req : RequestProfile)
    (hr : req.route = RouteKind.auditJson) (hm : req.method = HttpMethod.post)
    (hb : ¬ (req.bodyBytes > maxBodyBytes)) (hc : req.isJsonContentType = true)
    (hs : req.schemaValid = false) :
    admitG90Request req = 400 := by
  simp [admitG90Request, hr, hm, hb, hc, hs]

theorem audit_json_valid_is_200 (req : RequestProfile)
    (hr : req.route = RouteKind.auditJson) (hm : req.method = HttpMethod.post)
    (hb : ¬ (req.bodyBytes > maxBodyBytes)) (hc : req.isJsonContentType = true)
    (hs : req.schemaValid = true) :
    admitG90Request req = 200 := by
  simp [admitG90Request, hr, hm, hb, hc, hs]

theorem audit_sarif_valid_is_200 (req : RequestProfile)
    (hr : req.route = RouteKind.auditSarif) (hm : req.method = HttpMethod.post)
    (hb : ¬ (req.bodyBytes > maxBodyBytes)) (hc : req.isJsonContentType = true)
    (hs : req.schemaValid = true) :
    admitG90Request req = 200 := by
  simp [admitG90Request, hr, hm, hb, hc, hs]

theorem post_200_implies_bounded_valid (req : RequestProfile)
    (hr : req.route = RouteKind.auditJson)
    (h200 : admitG90Request req = 200) :
    req.method = HttpMethod.post ∧ req.bodyBytes ≤ maxBodyBytes ∧
      req.isJsonContentType = true ∧ req.schemaValid = true := by
  cases hm : req.method with
  | get => simp [admitG90Request, hr, hm] at h200
  | other => simp [admitG90Request, hr, hm] at h200
  | post =>
    simp only [admitG90Request, hr, hm, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h200
    by_cases hb : req.bodyBytes > maxBodyBytes
    · simp [hb] at h200
    · cases hc : req.isJsonContentType with
      | false => simp [hb, hc] at h200
      | true =>
        cases hs : req.schemaValid with
        | false => simp [hb, hc, hs] at h200
        | true =>
          exact ⟨rfl, Nat.le_of_not_lt hb, rfl, rfl⟩

theorem blocked_score_emits_one_sarif_error (s : Int) (h : s < scoreMinBps) :
    sarifErrorCount s = 1 := by
  have hne : ¬ (scoreMinBps ≤ s) := Int.not_le.mpr h
  simp [sarifErrorCount, isCertified, hne]

theorem certified_score_emits_zero_sarif_errors (s : Int) (h : s ≥ scoreMinBps) :
    sarifErrorCount s = 0 := by
  simp [sarifErrorCount, isCertified, h]

#print axioms unknown_route_always_404
#print axioms health_get_is_200
#print axioms health_non_get_is_405
#print axioms audit_json_non_post_is_405
#print axioms audit_json_oversize_is_413
#print axioms audit_sarif_oversize_is_413
#print axioms audit_json_bad_ctype_is_415
#print axioms audit_json_invalid_schema_is_400
#print axioms audit_json_valid_is_200
#print axioms audit_sarif_valid_is_200
#print axioms post_200_implies_bounded_valid
#print axioms blocked_score_emits_one_sarif_error
#print axioms certified_score_emits_zero_sarif_errors

end ProofGateG90Router
