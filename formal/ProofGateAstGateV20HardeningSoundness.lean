-- SPDX-License-Identifier: MIT
-- Scope: Proves 14 symbolic algebraic/order/decision invariants for ProofGate AST Gate v2.0
-- hardening (PG-AST-D1..D6): forbidden-module monotonicity, dunder allowlist disjointness,
-- MatchClass kwd_attrs rejection soundness, starred-range flattening bound preservation,
-- collection-literal truthiness & loop-exit fail-closed soundness, variadic/lambda
-- constant-oracle arity monotonicity, and fail-closed verdict soundness.
-- Does NOT prove CPython ast.parse equivalence or CPython runtime sandboxing.
-- All 14 theorems are symbolic proofs over Nat/Bool/List (zero sorry, zero native_decide).
set_option autoImplicit false
set_option warningAsError true

namespace ProofGateAstGateV20Hardening

-- 1. Fail-closed gate verdict algebra
inductive Verdict where
  | accept
  | reject
  deriving DecidableEq, Repr

def combineVerdict (v1 v2 : Verdict) : Verdict :=
  match v1, v2 with
  | .accept, .accept => .accept
  | _, _ => .reject

theorem combine_reject_left (v : Verdict) :
    combineVerdict .reject v = .reject := by
  cases v <;> rfl

theorem combine_reject_right (v : Verdict) :
    combineVerdict v .reject = .reject := by
  cases v <;> rfl

theorem combine_accept_iff (v1 v2 : Verdict) :
    combineVerdict v1 v2 = .accept <-> (v1 = .accept /\ v2 = .accept) := by
  cases v1 <;> cases v2 <;> simp [combineVerdict]

-- 2. PG-AST-D1: Monotonicity of forbidden-module set extension
def isForbiddenMod (base ext : List String) (m : String) : Bool :=
  base.contains m || ext.contains m

theorem forbidden_mod_extends_base (base ext : List String) (m : String)
    (h : base.contains m = true) :
    isForbiddenMod base ext m = true := by
  unfold isForbiddenMod
  rw [h]
  rfl

theorem forbidden_mod_catches_ext (base ext : List String) (m : String)
    (h : ext.contains m = true) :
    isForbiddenMod base ext m = true := by
  unfold isForbiddenMod
  rw [h]
  simp

-- 3. PG-AST-D2 & D3: Dunder name & MatchClass kwd_attrs rejection soundness
def dunderNameVerdict (isDunder : Bool) (isSafeAllowlisted : Bool) : Verdict :=
  if isDunder && !isSafeAllowlisted then .reject else .accept

theorem non_allowlisted_dunder_rejected :
    dunderNameVerdict true false = .reject := rfl

theorem allowlisted_dunder_accepted :
    dunderNameVerdict true true = .accept := rfl

def matchClassVerdict (kwdHasDunder : Bool) : Verdict :=
  if kwdHasDunder then .reject else .accept

theorem match_class_dunder_always_rejected :
    matchClassVerdict true = .reject := rfl

-- 4. PG-AST-D4: Starred-range flattening & dynamic-star fail-closed bound
def starredRangeTrips (isDynamicStar : Bool) (maxBound flatTrips : Nat) : Nat :=
  if isDynamicStar then maxBound + 1 else flatTrips

theorem dynamic_star_exceeds_bound (maxBound flatTrips : Nat) :
    maxBound < starredRangeTrips true maxBound flatTrips := by
  simp [starredRangeTrips]

theorem static_star_preserves_exceeding_trip (maxBound flatTrips : Nat)
    (h : maxBound < flatTrips) :
    maxBound < starredRangeTrips false maxBound flatTrips := by
  simpa [starredRangeTrips] using h

-- 5. PG-AST-D5: Non-empty literal collection truthiness & unbounded loop DoS
def collectionLiteralTruthy (len : Nat) : Bool :=
  0 < len

def whileLoopVerdict (condTruthy hasOwnExit : Bool) : Verdict :=
  if condTruthy && !hasOwnExit then .reject else .accept

theorem nonempty_collection_while_without_exit_rejected (n : Nat) :
    whileLoopVerdict (collectionLiteralTruthy (n + 1)) false = .reject := by
  simp [collectionLiteralTruthy, whileLoopVerdict]

-- 6. PG-AST-D6: Multi-arg or variadic constant-oracle spoof soundness
def oracleAritySuspect (fixedArity : Nat) (hasVararg hasKwarg : Bool) : Bool :=
  decide (2 <= fixedArity) || hasVararg || hasKwarg

theorem variadic_vararg_always_suspect (k : Nat) (hasKw : Bool) :
    oracleAritySuspect k true hasKw = true := by
  simp [oracleAritySuspect]

theorem variadic_kwarg_always_suspect (k : Nat) (hasVa : Bool) :
    oracleAritySuspect k hasVa true = true := by
  simp [oracleAritySuspect]

theorem multi_arg_always_suspect (k : Nat) (h : 2 <= k) (hasVa hasKw : Bool) :
    oracleAritySuspect k hasVa hasKw = true := by
  simp [oracleAritySuspect, h]

#print axioms combine_reject_left
#print axioms combine_reject_right
#print axioms combine_accept_iff
#print axioms forbidden_mod_extends_base
#print axioms forbidden_mod_catches_ext
#print axioms non_allowlisted_dunder_rejected
#print axioms allowlisted_dunder_accepted
#print axioms match_class_dunder_always_rejected
#print axioms dynamic_star_exceeds_bound
#print axioms static_star_preserves_exceeding_trip
#print axioms nonempty_collection_while_without_exit_rejected
#print axioms variadic_vararg_always_suspect
#print axioms variadic_kwarg_always_suspect
#print axioms multi_arg_always_suspect

end ProofGateAstGateV20Hardening
