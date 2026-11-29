/-
SPDX-FileCopyrightText: 2026 AlpLab Research
SPDX-License-Identifier: MIT

ProofGate CLI/Action AST v3.1 Hardening, TRT-EF93A815 Registry Gate,
and CreativeDC/IaI Quality-Weighted Vendi Soundness (Lean 4.36.0, Pure Init).
Zero unproved axioms, zero warnings, zero chr(36) policy compliant.
-/

set_option autoImplicit false
set_option warningAsError true

namespace ProofGateCliAstV3ActionVendi

/-- 3-state overflow-preserving integer abstract domain (CloakFEM v3.1). -/
inductive IntBound where
  | exact (v : Int)
  | overflowPos
  | overflowNeg
  | unknown
  deriving DecidableEq, Repr

def evalConstBound (v maxAbs : Int) : IntBound :=
  if v > maxAbs then .overflowPos
  else if v < -maxAbs then .overflowNeg
  else .exact v

def exceedsUpperLimit (ev : IntBound) (limit : Int) : Bool :=
  match ev with
  | .overflowPos => true
  | .exact v => decide (v > limit)
  | .overflowNeg => false
  | .unknown => false

/-- D7: Walrus NamedExpr (`x := e`) evaluates RHS and returns (exprBound, boundInScope). -/
def evalWalrusAssign (rhsVal maxAbs : Int) : IntBound × IntBound :=
  let b := evalConstBound rhsVal maxAbs
  (b, b)

theorem thm01_d7_walrus_const_propagation_catches_overflow (rhsVal maxAbs limit : Int)
    (h : rhsVal > maxAbs) :
    exceedsUpperLimit (evalWalrusAssign rhsVal maxAbs).1 limit = true ∧
    exceedsUpperLimit (evalWalrusAssign rhsVal maxAbs).2 limit = true := by
  simp [evalWalrusAssign, evalConstBound, h, exceedsUpperLimit]

/-- D7b: Call target resolution through inline Walrus NamedExpr `(p := pow)(...)`. -/
inductive CallFnExpr where
  | name (id : Nat)
  | walrus (lhsId : Nat) (rhsTarget : Nat)
  deriving DecidableEq, Repr

def resolveCallTarget : CallFnExpr → Nat
  | .name id => id
  | .walrus _ rhsTarget => rhsTarget

theorem thm02_d7_walrus_builtin_alias_resolves_target (lhsId builtinId : Nat) :
    resolveCallTarget (.walrus lhsId builtinId) = builtinId := by
  rfl

/-- D8 & D10: `.zfill` / `.ljust` / `.rjust` / `.center` / `.to_bytes` allocation guard. -/
def allocMethodRejects (widthEv : IntBound) (maxSeqRepeat : Int) : Bool :=
  exceedsUpperLimit widthEv maxSeqRepeat

theorem thm03_d8_d10_padding_and_tobytes_width_rejects_above_limit (w maxAbs maxSeqRepeat : Int)
    (hw : w > maxSeqRepeat) (hpos : maxSeqRepeat ≥ 0) (habs : maxAbs ≥ 0) :
    allocMethodRejects (evalConstBound w maxAbs) maxSeqRepeat = true := by
  unfold allocMethodRejects evalConstBound
  by_cases ho : w > maxAbs
  · simp [ho, exceedsUpperLimit]
  · have hno : ¬ (w < -maxAbs) := by omega
    simp [ho, hno, exceedsUpperLimit, hw]

/-- D9: Simultaneous 1-to-1 tuple destructuring snapshot semantics `(a, b) = (rhs1, rhs2)`. -/
def evalPairUnpack (envA envB : IntBound) : IntBound × IntBound :=
  (envB, envA)

theorem thm04_d9_simultaneous_pair_unpack_preserves_swap (v1 v2 : IntBound) :
    evalPairUnpack v1 v2 = (v2, v1) := by
  rfl

/-- D9b: Starred or arity-mismatched unpacking conservatively kills static bound to `.unknown`. -/
def evalUnpackSlot (exactArityMatch noStarred : Bool) (rhsBound : IntBound) : IntBound :=
  if exactArityMatch && noStarred then rhsBound else .unknown

theorem thm05_d9_starred_or_mismatched_unpack_kills_env (exactArityMatch noStarred : Bool)
    (rhsBound : IntBound) (h : exactArityMatch = false ∨ noStarred = false) :
    evalUnpackSlot exactArityMatch noStarred rhsBound = .unknown := by
  rcases h with rfl | rfl <;> simp [evalUnpackSlot]

/-- FLEX-202611290236-38B4D0: CLI `check-ast --ast-v3` & Action `INPUT_AST_V3` dispatch. -/
def cliCheckAstDispatch (useAstV3 v2Accept v3Accept : Bool) : Bool :=
  if useAstV3 then v3Accept else v2Accept

theorem thm06_cli_ast_v3_dispatch_soundness (v2Accept v3Accept : Bool) :
    cliCheckAstDispatch true v2Accept v3Accept = v3Accept ∧
    cliCheckAstDispatch false v2Accept v3Accept = v2Accept := by
  exact ⟨rfl, rfl⟩

/-- Fail-closed boolean flag parser for GitHub Action environment inputs (`0`=false, `1`=true, other=invalid). -/
def parseActionBoolCode (code : Nat) : Option Bool :=
  if code = 0 then some false
  else if code = 1 then some true
  else none

theorem thm07_action_runner_strict_bool_fail_closed (code : Nat) (h : code ≥ 2) :
    parseActionBoolCode code = none := by
  unfold parseActionBoolCode
  have h0 : code ≠ 0 := by omega
  have h1 : code ≠ 1 := by omega
  simp [h0, h1]

/-- Leading-hyphen CLI option-injection guard in `action_runner.py`. -/
def actionTargetAllowed (selfTestMode startsWithHyphen isExactSelfTest : Bool) : Bool :=
  if !startsWithHyphen then true
  else selfTestMode && isExactSelfTest

theorem thm08_action_runner_rejects_leading_hyphen_injection
    (selfTestMode isExactSelfTest : Bool)
    (h : ¬ (selfTestMode = true ∧ isExactSelfTest = true)) :
    actionTargetAllowed selfTestMode true isExactSelfTest = false := by
  unfold actionTargetAllowed
  cases selfTestMode <;> cases isExactSelfTest <;> simp_all

/-- TRT-EF93A815: Subcommand registry completeness & `feat/<paket_kodu>-<slug>` branch gate. -/
def cliRegistryAndBranchGate (missingSubcmds : Nat) (hasPaketPrefix hasDescriptiveSlug : Bool) : Bool :=
  decide (missingSubcmds = 0) && hasPaketPrefix && hasDescriptiveSlug

theorem thm09_trt_ef93a815_registry_and_branch_slug_gate
    (missingSubcmds : Nat) (hasPaketPrefix hasDescriptiveSlug : Bool)
    (h : 0 < missingSubcmds ∨ hasPaketPrefix = false ∨ hasDescriptiveSlug = false) :
    cliRegistryAndBranchGate missingSubcmds hasPaketPrefix hasDescriptiveSlug = false := by
  unfold cliRegistryAndBranchGate
  rcases h with hm | hp | hs
  · have hd : decide (missingSubcmds = 0) = false := decide_eq_false (by omega)
    rw [hd]
    simp
  · simp [hp]
  · cases hasPaketPrefix <;> simp [hs]

/-- KONU-4 CreativeDC + IaI Quality-Weighted Vendi (`qVS_2` in 1e-4 bps, Nguyen & Dieng ICML 2024). -/
def qvs2CrossAccept (safeCount totalCount vs2Bps minQvs2Bps : Nat) : Bool :=
  decide (0 < totalCount) && decide (minQvs2Bps * totalCount ≤ safeCount * vs2Bps)

def astVendiPortfolioAccept
    (safeCount totalCount vs2Bps minQvs2Bps : Nat) (hasDyadicClone strictAllSafe : Bool) : Bool :=
  (!hasDyadicClone) &&
  (!strictAllSafe || decide (safeCount = totalCount)) &&
  qvs2CrossAccept safeCount totalCount vs2Bps minQvs2Bps

theorem thm10_vendi_qvs2_rejects_when_any_clone_present
    (safeCount totalCount vs2Bps minQvs2Bps : Nat) (strictAllSafe : Bool) :
    astVendiPortfolioAccept safeCount totalCount vs2Bps minQvs2Bps true strictAllSafe = false := by
  simp [astVendiPortfolioAccept]

theorem thm11_vendi_qvs2_rejects_unsafe_member_in_strict_mode
    (safeCount totalCount vs2Bps minQvs2Bps : Nat) (hasClone : Bool)
    (hUnsafe : safeCount < totalCount) :
    astVendiPortfolioAccept safeCount totalCount vs2Bps minQvs2Bps hasClone true = false := by
  unfold astVendiPortfolioAccept
  have hd : decide (safeCount = totalCount) = false := decide_eq_false (by omega)
  rw [hd]
  cases hasClone <;> simp

theorem thm12_vendi_qvs2_exposes_unsafe_mutant_inflation (safeCount vs2Bps : Nat)
    (hSafe : safeCount ≤ 2) (hVs : vs2Bps ≤ 80000) :
    qvs2CrossAccept safeCount 8 vs2Bps 30000 = false := by
  unfold qvs2CrossAccept
  have hmul : safeCount * vs2Bps ≤ 2 * 80000 := Nat.mul_le_mul hSafe hVs
  have hlt : ¬ (30000 * 8 ≤ safeCount * vs2Bps) := by omega
  have hd : decide (30000 * 8 ≤ safeCount * vs2Bps) = false := decide_eq_false hlt
  rw [hd]
  simp

theorem thm13_vendi_showcase_8op_all_safe_passes_30000_floor (vs2Bps : Nat)
    (hVs : 70000 ≤ vs2Bps) :
    astVendiPortfolioAccept 8 8 vs2Bps 30000 false true = true := by
  unfold astVendiPortfolioAccept qvs2CrossAccept
  have hd : decide (30000 * 8 ≤ 8 * vs2Bps) = true := decide_eq_true (by omega)
  rw [hd]
  rfl

/-- Cross-domain BLG-BF595DAC IaI operator invariant: base-fee `B >= 0` prevents split-route tariff undercutting. -/
def continuousTariffCents (baseCents ratePerKmCents km : Nat) : Nat :=
  baseCents + ratePerKmCents * km

theorem thm14_alpess_veron_bft_no_split_route_undercut (baseCents ratePerKmCents d1 d2 : Nat) :
    continuousTariffCents baseCents ratePerKmCents (d1 + d2) ≤
    continuousTariffCents baseCents ratePerKmCents d1 + continuousTariffCents baseCents ratePerKmCents d2 := by
  unfold continuousTariffCents
  rw [Nat.mul_add]
  omega

/-- 6-Ring Pure-AST Supermodular Certification Gate `cliAstV31GateBps` in Int bps. -/
def cliAstV31PassCore (u1 u2 u3 u4 u5 u6 : Int) : Int :=
  5600
  + 172 * (u1 + u2 + u3 + u4 + u5 + u6)
  + 2 * (u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * u6 + u6 * u1)

def cliAstV31GateBps (typeOk : Bool) (r1 r2 r3 r4 r5 r6 : Int) : Int :=
  if !typeOk then
    -32000
  else if r1 < 0 || r1 > 100 || r2 < 0 || r2 > 100 || r3 < 0 || r3 > 100 ||
          r4 < 0 || r4 > 100 || r5 < 0 || r5 > 100 || r6 < 0 || r6 > 100 then
    -30000
  else if r1 < 60 || r2 < 60 || r3 < 60 || r4 < 60 || r5 < 60 || r6 < 60 then
    -27000
  else
    cliAstV31PassCore (r1 - 60) (r2 - 60) (r3 - 60) (r4 - 60) (r5 - 60) (r6 - 60)

theorem thm15_gate_rejects_bool_and_type_spoof (r1 r2 r3 r4 r5 r6 : Int) :
    cliAstV31GateBps false r1 r2 r3 r4 r5 r6 = -32000 := by
  rfl

theorem thm16_gate_anchors_min_lock80_max :
    cliAstV31GateBps true 60 60 60 60 60 60 = 5600 ∧
    cliAstV31GateBps true 80 80 80 80 80 80 = 31040 ∧
    cliAstV31GateBps true 100 100 100 100 100 100 = 66080 := by
  decide

theorem thm17_gate_separation_cliff_32600 (u1 u2 u3 u4 u5 u6 : Int)
    (h1 : 0 ≤ u1) (h2 : 0 ≤ u2) (h3 : 0 ≤ u3) (h4 : 0 ≤ u4) (h5 : 0 ≤ u5) (h6 : 0 ≤ u6) :
    cliAstV31PassCore u1 u2 u3 u4 u5 u6 - (-27000) ≥ 32600 := by
  unfold cliAstV31PassCore
  have p12 : 0 ≤ u1 * u2 := Int.mul_nonneg h1 h2
  have p23 : 0 ≤ u2 * u3 := Int.mul_nonneg h2 h3
  have p34 : 0 ≤ u3 * u4 := Int.mul_nonneg h3 h4
  have p45 : 0 ≤ u4 * u5 := Int.mul_nonneg h4 h5
  have p56 : 0 ≤ u5 * u6 := Int.mul_nonneg h5 h6
  have p61 : 0 ≤ u6 * u1 := Int.mul_nonneg h6 h1
  omega

theorem thm18_gate_unit_step_ge_172 (u1 u2 u3 u4 u5 u6 : Int)
    (h2 : 0 ≤ u2) (h6 : 0 ≤ u6) :
    cliAstV31PassCore (u1 + 1) u2 u3 u4 u5 u6 - cliAstV31PassCore u1 u2 u3 u4 u5 u6 ≥ 172 := by
  unfold cliAstV31PassCore
  simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
  omega

theorem thm19_gate_cyclic_mixed_hessians_eq_2 (u1 u2 u3 u4 u5 u6 : Int) :
    (cliAstV31PassCore (u1 + 1) (u2 + 1) u3 u4 u5 u6
      - cliAstV31PassCore (u1 + 1) u2 u3 u4 u5 u6
      - cliAstV31PassCore u1 (u2 + 1) u3 u4 u5 u6
      + cliAstV31PassCore u1 u2 u3 u4 u5 u6 = 2) ∧
    (cliAstV31PassCore (u1 + 1) u2 u3 u4 u5 (u6 + 1)
      - cliAstV31PassCore (u1 + 1) u2 u3 u4 u5 u6
      - cliAstV31PassCore u1 u2 u3 u4 u5 (u6 + 1)
      + cliAstV31PassCore u1 u2 u3 u4 u5 u6 = 2) := by
  constructor <;> {
    unfold cliAstV31PassCore
    simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
    omega
  }

theorem thm20_gate_live_witness_score :
    cliAstV31GateBps true 100 100 100 100 95 100 = 64420 := by
  decide

#print axioms thm01_d7_walrus_const_propagation_catches_overflow
#print axioms thm02_d7_walrus_builtin_alias_resolves_target
#print axioms thm03_d8_d10_padding_and_tobytes_width_rejects_above_limit
#print axioms thm04_d9_simultaneous_pair_unpack_preserves_swap
#print axioms thm05_d9_starred_or_mismatched_unpack_kills_env
#print axioms thm06_cli_ast_v3_dispatch_soundness
#print axioms thm07_action_runner_strict_bool_fail_closed
#print axioms thm08_action_runner_rejects_leading_hyphen_injection
#print axioms thm09_trt_ef93a815_registry_and_branch_slug_gate
#print axioms thm10_vendi_qvs2_rejects_when_any_clone_present
#print axioms thm11_vendi_qvs2_rejects_unsafe_member_in_strict_mode
#print axioms thm12_vendi_qvs2_exposes_unsafe_mutant_inflation
#print axioms thm13_vendi_showcase_8op_all_safe_passes_30000_floor
#print axioms thm14_alpess_veron_bft_no_split_route_undercut
#print axioms thm15_gate_rejects_bool_and_type_spoof
#print axioms thm16_gate_anchors_min_lock80_max
#print axioms thm17_gate_separation_cliff_32600
#print axioms thm18_gate_unit_step_ge_172
#print axioms thm19_gate_cyclic_mixed_hessians_eq_2
#print axioms thm20_gate_live_witness_score


/-- v3.2.0 D11: Format-specifier and expandtabs width guard soundness. -/
def formatWidthDecision (width maxSeqRepeat : Nat) : Bool :=
  width ≤ maxSeqRepeat

theorem thm21_d11_format_width_bomb_rejects (width maxSeqRepeat : Nat)
    (h : maxSeqRepeat < width) :
    formatWidthDecision width maxSeqRepeat = false := by
  unfold formatWidthDecision
  exact decide_eq_false (Nat.not_le.mpr h)

/-- v3.2.0 D12: Unbounded iterator (iter(fn, sentinel), itertools.count/cycle/repeat) without local exit rejects. -/
def unboundedIterLoopDecision (isUnboundedIter hasOwnExit : Bool) : Bool :=
  if isUnboundedIter && !hasOwnExit then false else true

theorem thm22_d12_unbounded_iter_without_exit_rejects :
    unboundedIterLoopDecision true false = false := by
  rfl

/-- v3.2.0 D13: Indirect builtin alias (default-arg, lambda, subscript, star-unpack, comprehension) preserves rejection. -/
def indirectAliasPowDecision (resolvedIsPow : Bool) (exp maxPowExp : Nat) : Bool :=
  if resolvedIsPow && decide (maxPowExp < exp) then false else true

theorem thm23_d13_indirect_alias_pow_rejects (exp maxPowExp : Nat)
    (h : maxPowExp < exp) :
    indirectAliasPowDecision true exp maxPowExp = false := by
  unfold indirectAliasPowDecision
  simp [h]

/-- v3.2.0 D14: GitHub Action mode=check-ast-v3 NEVER silently downgrades even when action.yml default sets INPUT_AST_V3=false. -/
inductive ActionAstMode where
  | checkAst
  | checkAstV3
  deriving DecidableEq

def effectiveAstV3Flag (m : ActionAstMode) (inputAstV3 : Bool) : Bool :=
  match m with
  | .checkAstV3 => true
  | .checkAst => inputAstV3

theorem thm24_d14_check_ast_v3_never_downgrades (inputAstV3 : Bool) :
    effectiveAstV3Flag .checkAstV3 inputAstV3 = true := by
  rfl

#print axioms thm21_d11_format_width_bomb_rejects
#print axioms thm22_d12_unbounded_iter_without_exit_rejects
#print axioms thm23_d13_indirect_alias_pow_rejects
#print axioms thm24_d14_check_ast_v3_never_downgrades

end ProofGateCliAstV3ActionVendi
