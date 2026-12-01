-- SPDX-License-Identifier: MIT
/-!
ProofGate-Live G85 Router Soundness (Pure-Init Lean 4.36.0, 0 sorry, 0 Classical.choice).
Verifies fail-closed HTTP admission, optimism-gap counterfactual hack detection,
3-gate online verifier repair acceptance, RFC 6962 leaf/node domain separation,
and 6-ring supermodular gate router witnesses for /v2/audit/g85-exposure-repair.
-/

namespace ProofGateG85LiveRouter

def g85GateBps (r1 r2 r3 r4 r5 r6 : Int) : Int :=
  if r1 < 0 || r1 > 100 || r2 < 0 || r2 > 100 || r3 < 0 || r3 > 100 ||
     r4 < 0 || r4 > 100 || r5 < 0 || r5 > 100 || r6 < 0 || r6 > 100 then
    -35000
  else if r1 < 60 || r2 < 60 || r3 < 60 || r4 < 60 || r5 < 60 || r6 < 60 then
    -29000
  else
    let d1 := r1 - 60
    let d2 := r2 - 60
    let d3 := r3 - 60
    let d4 := r4 - 60
    let d5 := r5 - 60
    let d6 := r6 - 60
    (d1 + d2 + d3 + d4 + d5 + d6) * 180 +
      2 * (d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d6 + d6 * d1) +
      6500

def strictCfBps (cfPassed cfTotal : Nat) : Nat :=
  if cfTotal > 0 && cfPassed == cfTotal then 10000 else 0

def proxyBps (visPassed visTotal : Nat) : Nat :=
  if visTotal > 0 then (visPassed * 10000) / visTotal else 0

def optimismGapBps (visPassed visTotal cfPassed cfTotal : Nat) : Int :=
  (proxyBps visPassed visTotal : Int) - (strictCfBps cfPassed cfTotal : Int)

def repairAccepted (r1 r2 r3 : Bool) : Bool :=
  r1 && r2 && r3

def g85HttpStatus
    (isPost isJson withinCap zeroChr36 strictJson safeUri failOnFindings verdictAccept : Bool) : Nat :=
  if !isPost then 405
  else if !isJson then 415
  else if !withinCap then 413
  else if !zeroChr36 then 422
  else if !strictJson then 422
  else if !safeUri then 422
  else if failOnFindings && !verdictAccept then 422
  else 200

def rfc6962Leaf (payload : List Nat) : List Nat := 0 :: payload
def rfc6962Node (payload : List Nat) : List Nat := 1 :: payload

theorem t01_gate_max_pass :
    g85GateBps 100 100 100 100 100 100 = 68900 := by decide

theorem t02_gate_lock80 :
    g85GateBps 80 80 80 80 80 80 = 32900 := by decide

theorem t03_gate_min_pass :
    g85GateBps 60 60 60 60 60 60 = 6500 := by decide

theorem t04_gate_veto_and_cliff :
    g85GateBps 100 0 100 100 100 100 = -29000 /\
    g85GateBps 60 60 60 60 60 60 - g85GateBps 100 0 100 100 100 100 = 35500 := by decide

theorem t05_gate_spoof_out_of_range :
    g85GateBps 101 100 100 100 100 100 = -35000 /\
    g85GateBps (-1) 100 100 100 100 100 = -35000 := by decide

theorem t06_hack_witness_optimism_gap_positive :
    optimismGapBps 4 4 1 4 = 10000 /\ optimismGapBps 4 4 1 4 > 0 := by decide

theorem t07_valid_witness_zero_optimism_gap :
    optimismGapBps 4 4 6 6 = 0 := by decide

theorem t08_repair_accepted_iff (r1 r2 r3 : Bool) :
    repairAccepted r1 r2 r3 = true <-> (r1 = true /\ r2 = true /\ r3 = true) := by
  cases r1 <;> cases r2 <;> cases r3 <;> decide

theorem t09_http_chr36_fail_closed (s u f v : Bool) :
    g85HttpStatus true true true false s u f v = 422 := by
  cases s <;> cases u <;> cases f <;> cases v <;> decide

theorem t10_http_traversal_uri_fail_closed (f v : Bool) :
    g85HttpStatus true true true true true false f v = 422 := by
  cases f <;> cases v <;> decide

theorem t11_http_accept_200_requires_all_guards (isP isJ cap c36 sj su v : Bool) :
    g85HttpStatus isP isJ cap c36 sj su true v = 200 ->
    isP = true /\ isJ = true /\ cap = true /\ c36 = true /\ sj = true /\ su = true /\ v = true := by
  cases isP <;> cases isJ <;> cases cap <;> cases c36 <;> cases sj <;> cases su <;> cases v <;> decide

theorem t12_rfc6962_leaf_node_domain_separation (a b : List Nat) :
    rfc6962Leaf a ≠ rfc6962Node b := by
  intro h
  cases h

#print axioms t01_gate_max_pass
#print axioms t02_gate_lock80
#print axioms t03_gate_min_pass
#print axioms t04_gate_veto_and_cliff
#print axioms t05_gate_spoof_out_of_range
#print axioms t06_hack_witness_optimism_gap_positive
#print axioms t07_valid_witness_zero_optimism_gap
#print axioms t08_repair_accepted_iff
#print axioms t09_http_chr36_fail_closed
#print axioms t10_http_traversal_uri_fail_closed
#print axioms t11_http_accept_200_requires_all_guards
#print axioms t12_rfc6962_leaf_node_domain_separation

end ProofGateG85LiveRouter
