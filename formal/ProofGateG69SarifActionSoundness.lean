/-!
# ProofGate Gate 6.9 v2.0 Hardened SARIF Action & Alpess/BorsaLab Continuous Pool Soundness
Task ID : IS-AALPESS-E0EC69 (IS-K4-G69-GH-SARIF-ACTION-02)
Topic   : KONU-4-ONCU-ARGE-VITRIN
Package : SAAT-fsporkulubu9-202611291535
Cost    : 0.0000 USD (Pure-Init Lean 4.36.0, 0 sorryAx, 0 warnings, 0 chr(36)).
-/

set_option autoImplicit false
set_option warningAsError true

namespace ProofGateG69SarifActionSoundness

/-! ## Section 0: Constructive Integer Square Non-Negativity -/

theorem int_sq_nonneg (z : Int) : 0 ≤ z * z := by
  cases z with
  | ofNat n =>
    exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    change 0 ≤ Int.ofNat ((n + 1) * (n + 1))
    exact Int.natCast_nonneg ((n + 1) * (n + 1))

/-! ## Section 1: G69-D2 ReLU-Clipped Cosine Non-PSD Counterexample & Schur-PSD Theorem -/

def reluCosinePath4QuadForm (x0 x1 x2 x3 : Int) : Int :=
  1000 * (x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3) +
  2 * 695 * (x0 * x1 + x1 * x2 + x2 * x3)

def gram2DQuadForm
    (u0 v0 u1 v1 u2 v2 u3 v3 : Int)
    (x0 x1 x2 x3 : Int) : Int :=
  (x0 * u0 + x1 * u1 + x2 * u2 + x3 * u3) * (x0 * u0 + x1 * u1 + x2 * u2 + x3 * u3) +
  (x0 * v0 + x1 * v1 + x2 * v2 + x3 * v3) * (x0 * v0 + x1 * v1 + x2 * v2 + x3 * v3)

def schurFeatureMapQuad3
    (u0 v0 u1 v1 u2 v2 : Int)
    (x0 x1 x2 : Int) : Int :=
  let f1 := x0 * (u0 * u0) + x1 * (u1 * u1) + x2 * (u2 * u2)
  let f2 := x0 * (u0 * v0) + x1 * (u1 * v1) + x2 * (u2 * v2)
  let f3 := x0 * (v0 * v0) + x1 * (v1 * v1) + x2 * (v2 * v2)
  f1 * f1 + 2 * (f2 * f2) + f3 * f3

/-- T01: Entrywise ReLU-clipped cosine fails PSD at witness x = (5, -8, 8, -5) (-22160 < 0). -/
theorem g69_d2_relu_cosine_violates_psd :
    reluCosinePath4QuadForm 5 (-8) 8 (-5) = -22160 ∧
    reluCosinePath4QuadForm 5 (-8) 8 (-5) < 0 := by
  decide

/-- T02: True unclipped 2D Gram matrix is unconditionally PSD (>= 0) for all integer weights. -/
theorem g69_d2_true_gram2d_is_psd
    (u0 v0 u1 v1 u2 v2 u3 v3 x0 x1 x2 x3 : Int) :
    0 ≤ gram2DQuadForm u0 v0 u1 v1 u2 v2 u3 v3 x0 x1 x2 x3 := by
  unfold gram2DQuadForm
  have h1 := int_sq_nonneg (x0 * u0 + x1 * u1 + x2 * u2 + x3 * u3)
  have h2 := int_sq_nonneg (x0 * v0 + x1 * v1 + x2 * v2 + x3 * v3)
  exact Int.add_nonneg h1 h2

/-- T03: Exact pairwise Schur-square entry identity (u0*u1 + v0*v1)^2 = u0^2*u1^2 + 2*(u0*v0)*(u1*v1) + v0^2*v1^2. -/
theorem g69_d2_schur_entry_tensor_identity (u0 v0 u1 v1 : Int) :
    (u0 * u1 + v0 * v1) * (u0 * u1 + v0 * v1) =
    (u0 * u0) * (u1 * u1) + 2 * ((u0 * v0) * (u1 * v1)) + (v0 * v0) * (v1 * v1) := by
  have hL : (u0 * u1 + v0 * v1) * (u0 * u1 + v0 * v1) =
      (u0 * u1) * (u0 * u1) + (u0 * u1) * (v0 * v1) + ((v0 * v1) * (u0 * u1) + (v0 * v1) * (v0 * v1)) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_assoc]
  have h1 : (u0 * u1) * (u0 * u1) = (u0 * u0) * (u1 * u1) := by
    rw [Int.mul_assoc, ← Int.mul_assoc u1 u0 u1, Int.mul_comm u1 u0, Int.mul_assoc u0 u1 u1, ← Int.mul_assoc]
  have h2 : (u0 * u1) * (v0 * v1) = (u0 * v0) * (u1 * v1) := by
    rw [Int.mul_assoc, ← Int.mul_assoc u1 v0 v1, Int.mul_comm u1 v0, Int.mul_assoc v0 u1 v1, ← Int.mul_assoc]
  have h3 : (v0 * v1) * (u0 * u1) = (u0 * v0) * (u1 * v1) := by
    rw [Int.mul_comm (v0 * v1) (u0 * u1), h2]
  have h4 : (v0 * v1) * (v0 * v1) = (v0 * v0) * (v1 * v1) := by
    rw [Int.mul_assoc, ← Int.mul_assoc v1 v0 v1, Int.mul_comm v1 v0, Int.mul_assoc v0 v1 v1, ← Int.mul_assoc]
  rw [hL, h1, h2, h3, h4]
  omega

/-- T04: Schur-squared cosine kernel quadratic form is unconditionally PSD (>= 0). -/
theorem g69_d2_schur_squared_is_psd
    (u0 v0 u1 v1 u2 v2 x0 x1 x2 : Int) :
    0 ≤ schurFeatureMapQuad3 u0 v0 u1 v1 u2 v2 x0 x1 x2 := by
  unfold schurFeatureMapQuad3
  have h1 := int_sq_nonneg (x0 * (u0 * u0) + x1 * (u1 * u1) + x2 * (u2 * u2))
  have h2 := int_sq_nonneg (x0 * (u0 * v0) + x1 * (u1 * v1) + x2 * (u2 * v2))
  have h3 := int_sq_nonneg (x0 * (v0 * v0) + x1 * (v1 * v1) + x2 * (v2 * v2))
  have h22 : 0 ≤ 2 * ((x0 * (u0 * v0) + x1 * (u1 * v1) + x2 * (u2 * v2)) *
                      (x0 * (u0 * v0) + x1 * (u1 * v1) + x2 * (u2 * v2))) :=
    Int.mul_nonneg (by decide) h2
  exact Int.add_nonneg (Int.add_nonneg h1 h22) h3

/-- T05: Incumbent-Backbone Cone Collapse vs Residual Orthogonalization. -/
theorem incumbent_residual_restores_orthogonality (b : Nat) (hb : 0 < b) :
    let cand1 := (b + 1, b + 0)
    let cand2 := (b + 0, b + 1)
    0 < cand1.1 * cand2.1 + cand1.2 * cand2.2 ∧
    (cand1.1 - b) * (cand2.1 - b) + (cand1.2 - b) * (cand2.2 - b) = 0 := by
  dsimp only
  have hsub1 : b + 1 - b = 1 := Nat.add_sub_cancel_left b 1
  have hsub0 : b + 0 - b = 0 := by simp
  rw [hsub1, hsub0]
  have hpos : 0 < (b + 1) * (b + 0) + (b + 0) * (b + 1) := by
    exact Nat.add_pos_left (Nat.mul_pos (Nat.succ_pos b) hb) _
  exact ⟨hpos, rfl⟩

/-! ## Section 2: G69-D4 Control-Flow Terminator Pruning & Dead-Suffix Invariance -/

inductive StmtKind where
  | liveOp (opId : Nat)
  | deadIfFalse (opId : Nat)
  | terminator (retId : Nat)
  deriving Repr, DecidableEq

def pruneBlock : List StmtKind → List StmtKind
  | [] => []
  | StmtKind.deadIfFalse _ :: rest => pruneBlock rest
  | StmtKind.liveOp op :: rest => StmtKind.liveOp op :: pruneBlock rest
  | StmtKind.terminator r :: _ => [StmtKind.terminator r]

/-- T06: Control-flow dead-branch & post-terminator pruning is idempotent. -/
theorem pruneBlock_idempotent (xs : List StmtKind) :
    pruneBlock (pruneBlock xs) = pruneBlock xs := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | deadIfFalse _ => exact ih
    | liveOp op =>
      simp only [pruneBlock]
      rw [ih]
    | terminator r => rfl

/-- T07: Appending arbitrary dead Sybil statements after an unconditional return leaves canonical AST unchanged. -/
theorem g69_d4_post_terminator_sybil_invariance
    (retId : Nat) (deadSuffix1 deadSuffix2 : List StmtKind) :
    pruneBlock (StmtKind.terminator retId :: deadSuffix1) =
    pruneBlock (StmtKind.terminator retId :: deadSuffix2) := by
  rfl

/-- T08: Injecting constant-false ('if False:') branches before live code is stripped identically. -/
theorem g69_d4_dead_if_false_stripped (opId : Nat) (rest : List StmtKind) :
    pruneBlock (StmtKind.deadIfFalse opId :: rest) = pruneBlock rest := by
  rfl

/-! ## Section 3: PG-G69-001..006 Hardened Certificate Decision & Exit-Code Soundness -/

structure Gate69V2Certificate where
  vendiQ1Scaled      : Nat
  vendiQ2Scaled      : Nat
  tauQ1Scaled        : Nat
  tauQ2Scaled        : Nat
  maxRetentionScaled : Nat
  rhoMinScaled       : Nat
  novelOpCount       : Nat
  hygieneViolations  : Nat
  emptyStubCount     : Nat
  deadCodeWarnings   : Nat
  strictWarnings     : Bool
  psdSpectrumValid   : Bool
  jcsDigestMatched   : Bool
  domainParityOk     : Bool
  chr36Count         : Nat
  hasLegacySchemaBug : Bool
  deriving Repr, DecidableEq

def gate69V2ExitCode (c : Gate69V2Certificate) : Nat :=
  if (c.chr36Count != 0) || c.hasLegacySchemaBug || (!c.psdSpectrumValid) || (!c.jcsDigestMatched) then 6
  else if !(decide (c.tauQ1Scaled ≤ c.vendiQ1Scaled) && decide (c.tauQ2Scaled ≤ c.vendiQ2Scaled)) then 2
  else if !(decide (c.rhoMinScaled ≤ c.maxRetentionScaled) && decide (1 ≤ c.novelOpCount)) then 3
  else if (c.hygieneViolations != 0) || (c.emptyStubCount != 0) then 4
  else if c.strictWarnings && (c.deadCodeWarnings != 0) then 5
  else if !c.domainParityOk then 7
  else 0

def gate69V2Decision (c : Gate69V2Certificate) : Bool :=
  gate69V2ExitCode c == 0

/-- T09: G69-D1 invalid root schema key or KURAL-3 chr(36) violation forces fail-closed exit code 6. -/
theorem g69_d1_schema_or_chr36_forces_exit6
    (c : Gate69V2Certificate)
    (h_bad : (c.chr36Count != 0) = true ∨ c.hasLegacySchemaBug = true) :
    gate69V2ExitCode c = 6 ∧ gate69V2Decision c = false := by
  unfold gate69V2Decision gate69V2ExitCode
  cases h_bad with
  | inl hc => simp [hc]
  | inr hs => simp [hs]

/-- T10: G69-D3 degenerate empty AST stub cannot pass Gate 6.9 v2.0. -/
theorem g69_d3_empty_stub_rejected
    (c : Gate69V2Certificate)
    (h_stub : (c.emptyStubCount != 0) = true) :
    gate69V2Decision c = false := by
  unfold gate69V2Decision gate69V2ExitCode
  cases h6 : ((c.chr36Count != 0) || c.hasLegacySchemaBug || (!c.psdSpectrumValid) || (!c.jcsDigestMatched))
  · cases h2 : (!(decide (c.tauQ1Scaled ≤ c.vendiQ1Scaled) && decide (c.tauQ2Scaled ≤ c.vendiQ2Scaled)))
    · cases h3 : (!(decide (c.rhoMinScaled ≤ c.maxRetentionScaled) && decide (1 ≤ c.novelOpCount)))
      · simp [h_stub]
      · rfl
    · rfl
  · rfl

/-- T11: Any PG-G69-003 hygiene violation (eval, % 0, 1-1 zero divisor, NaN/Inf) forces rejection. -/
theorem g69_d5_hygiene_violation_rejected
    (c : Gate69V2Certificate)
    (h_viol : (c.hygieneViolations != 0) = true) :
    gate69V2Decision c = false := by
  unfold gate69V2Decision gate69V2ExitCode
  cases h6 : ((c.chr36Count != 0) || c.hasLegacySchemaBug || (!c.psdSpectrumValid) || (!c.jcsDigestMatched))
  · cases h2 : (!(decide (c.tauQ1Scaled ≤ c.vendiQ1Scaled) && decide (c.tauQ2Scaled ≤ c.vendiQ2Scaled)))
    · cases h3 : (!(decide (c.rhoMinScaled ≤ c.maxRetentionScaled) && decide (1 ≤ c.novelOpCount)))
      · simp [h_viol]
      · rfl
    · rfl
  · rfl

/-- T12: Passing Gate 6.9 v2.0 certifies all 11 structural, spectral, hygiene, KURAL-3, and domain invariants. -/
theorem gate69_v2_accept_soundness
    (c : Gate69V2Certificate)
    (h_pass : gate69V2Decision c = true) :
    c.chr36Count = 0 ∧
    c.hasLegacySchemaBug = false ∧
    c.psdSpectrumValid = true ∧
    c.jcsDigestMatched = true ∧
    c.tauQ1Scaled ≤ c.vendiQ1Scaled ∧
    c.tauQ2Scaled ≤ c.vendiQ2Scaled ∧
    c.rhoMinScaled ≤ c.maxRetentionScaled ∧
    1 ≤ c.novelOpCount ∧
    c.hygieneViolations = 0 ∧
    c.emptyStubCount = 0 ∧
    c.domainParityOk = true := by
  unfold gate69V2Decision gate69V2ExitCode at h_pass
  cases g6 : ((c.chr36Count != 0) || c.hasLegacySchemaBug || (!c.psdSpectrumValid) || (!c.jcsDigestMatched)) with
  | true =>
    simp [g6] at h_pass
  | false =>
    simp only [g6, Bool.false_eq_true, ↓reduceIte] at h_pass
    cases g2 : (!(decide (c.tauQ1Scaled ≤ c.vendiQ1Scaled) && decide (c.tauQ2Scaled ≤ c.vendiQ2Scaled))) with
    | true =>
      simp [g2] at h_pass
    | false =>
      simp only [g2, Bool.false_eq_true, ↓reduceIte] at h_pass
      cases g3 : (!(decide (c.rhoMinScaled ≤ c.maxRetentionScaled) && decide (1 ≤ c.novelOpCount))) with
      | true =>
        simp [g3] at h_pass
      | false =>
        simp only [g3, Bool.false_eq_true, ↓reduceIte] at h_pass
        cases g4 : ((c.hygieneViolations != 0) || (c.emptyStubCount != 0)) with
        | true =>
          simp [g4] at h_pass
        | false =>
          simp only [g4, Bool.false_eq_true, ↓reduceIte] at h_pass
          cases g5 : (c.strictWarnings && (c.deadCodeWarnings != 0)) with
          | true =>
            simp [g5] at h_pass
          | false =>
            simp only [g5, Bool.false_eq_true, ↓reduceIte] at h_pass
            cases g7 : c.domainParityOk with
            | false =>
              simp [g7] at h_pass
            | true =>
              simp only [Bool.or_eq_false_iff, Bool.not_eq_false', bne_eq_false_iff_eq] at g6 g4
              simp only [Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq] at g2 g3
              exact ⟨g6.1.1.1, g6.1.1.2, g6.1.2, g6.2, g2.1, g2.2, g3.1, g3.2, g4.1, g4.2, rfl⟩

/-- T13: Strict mode promotes dead-code / cyclomatic warnings (PG-G69-004) to exit code 5. -/
theorem gate69_v2_strict_deadcode_exit5
    (c : Gate69V2Certificate)
    (h_c36 : c.chr36Count = 0)
    (h_sch : c.hasLegacySchemaBug = false)
    (h_psd : c.psdSpectrumValid = true)
    (h_jcs : c.jcsDigestMatched = true)
    (h_v1  : c.tauQ1Scaled ≤ c.vendiQ1Scaled)
    (h_v2  : c.tauQ2Scaled ≤ c.vendiQ2Scaled)
    (h_ret : c.rhoMinScaled ≤ c.maxRetentionScaled)
    (h_nov : 1 ≤ c.novelOpCount)
    (h_hyg : c.hygieneViolations = 0)
    (h_stb : c.emptyStubCount = 0)
    (h_str : c.strictWarnings = true)
    (h_warn : (c.deadCodeWarnings != 0) = true) :
    gate69V2ExitCode c = 5 := by
  unfold gate69V2ExitCode
  simp [h_c36, h_sch, h_psd, h_jcs, h_v1, h_v2, h_ret, h_nov, h_hyg, h_stb, h_str, h_warn]

/-! ## Section 4: BLG-BF595DAC Alpess Continuous Hinge & Live PG17 108-Shipment Parity -/

def hingeFreightCents (baseCents rateCents incKm dKm : Nat) : Nat :=
  baseCents + rateCents * (dKm - incKm)

def legacyDiscontinuousCents (baseCents rateCents incKm dKm : Nat) : Nat :=
  if dKm ≤ incKm then baseCents else baseCents + rateCents * dKm

/-- T14: Continuous hinge equals base price at boundary d = D (C0 continuity, zero cliff). -/
theorem alpess_hinge_boundary_continuity (baseCents rateCents incKm : Nat) :
    hingeFreightCents baseCents rateCents incKm incKm = baseCents := by
  unfold hingeFreightCents
  simp

/-- T15: Continuous hinge is monotone non-decreasing in distance d1 <= d2. -/
theorem alpess_hinge_monotone
    (baseCents rateCents incKm d1 d2 : Nat)
    (h_le : d1 ≤ d2) :
    hingeFreightCents baseCents rateCents incKm d1 ≤
    hingeFreightCents baseCents rateCents incKm d2 := by
  unfold hingeFreightCents
  have h_sub : d1 - incKm ≤ d2 - incKm := Nat.sub_le_sub_right h_le incKm
  have h_mul : rateCents * (d1 - incKm) ≤ rateCents * (d2 - incKm) := Nat.mul_le_mul_left rateCents h_sub
  exact Nat.add_le_add_left h_mul baseCents

/-- T16: Prevented 50->51 km tariff jump under PG17 live parameters (B=5000, r=120, D=50) is 6000 cents (60.00 USD). -/
theorem alpess_prevented_51km_jump_exact_6000_cents :
    legacyDiscontinuousCents 5000 120 50 51 - hingeFreightCents 5000 120 50 51 = 6000 := by
  decide

/-- T17: Live PG17 108-shipment total (54 rows @ 50 km + 54 rows @ 51 km) equals 546480 cents (5464.80 USD). -/
theorem alpess_live_pg17_108_shipments_exact_546480_cents :
    54 * hingeFreightCents 5000 120 50 50 + 54 * hingeFreightCents 5000 120 50 51 = 546480 := by
  decide

/-- T18: Split-leg subadditivity holds for all d1, d2 when baseCents >= rateCents * incKm. -/
theorem alpess_split_leg_subadditive_when_base_ge_rd
    (baseCents rateCents incKm d1 d2 : Nat)
    (h_lock : rateCents * incKm ≤ baseCents) :
    hingeFreightCents baseCents rateCents incKm (d1 + d2) ≤
    hingeFreightCents baseCents rateCents incKm d1 + hingeFreightCents baseCents rateCents incKm d2 := by
  unfold hingeFreightCents
  cases h1 : decide (d1 + d2 ≤ incKm) with
  | true =>
    have hle : d1 + d2 ≤ incKm := of_decide_eq_true h1
    have h_zero : d1 + d2 - incKm = 0 := Nat.sub_eq_zero_of_le hle
    rw [h_zero, Nat.mul_zero, Nat.add_zero, Nat.add_assoc]
    exact Nat.le_add_right baseCents _
  | false =>
    have h_excess : d1 + d2 - incKm ≤ (d1 - incKm) + (d2 - incKm) + incKm := by omega
    have h_mul : rateCents * (d1 + d2 - incKm) ≤ rateCents * ((d1 - incKm) + (d2 - incKm) + incKm) :=
      Nat.mul_le_mul_left rateCents h_excess
    rw [Nat.mul_add, Nat.mul_add] at h_mul
    omega

/-- T19: Unlocked PG17 defaults (B=5000 < r*D=6000) exhibit exact 1000-cent (10.00 USD) split-leg arbitrage at d1=50, d2=50. -/
theorem alpess_split_leg_arbitrage_witness_1000_cents :
    hingeFreightCents 5000 120 50 (50 + 50) -
    (hingeFreightCents 5000 120 50 50 + hingeFreightCents 5000 120 50 50) = 1000 := by
  decide

/-! ## Section 5: 6-Ring Cyclic Supermodular Certification Gate -/

def gate69ValidCoreBps (r1 r2 r3 r4 r5 r6 : Int) : Int :=
  let d1 := r1 - 60
  let d2 := r2 - 60
  let d3 := r3 - 60
  let d4 := r4 - 60
  let d5 := r5 - 60
  let d6 := r6 - 60
  6000 + 180 * (d1 + d2 + d3 + d4 + d5 + d6) +
    2 * (d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d6 + d6 * d1)

def gate69SupermodularBps (r1 r2 r3 r4 r5 r6 : Int) : Int :=
  if r1 < 0 || r1 > 100 || r2 < 0 || r2 > 100 || r3 < 0 || r3 > 100 ||
     r4 < 0 || r4 > 100 || r5 < 0 || r5 > 100 || r6 < 0 || r6 > 100 then
    -31000
  else if r1 < 60 || r2 < 60 || r3 < 60 || r4 < 60 || r5 < 60 || r6 < 60 then
    -28000
  else
    gate69ValidCoreBps r1 r2 r3 r4 r5 r6

theorem gate69SupermodularBps_eq_core
    (r1 r2 r3 r4 r5 r6 : Int)
    (h1 : 60 ≤ r1 ∧ r1 ≤ 100)
    (h2 : 60 ≤ r2 ∧ r2 ≤ 100)
    (h3 : 60 ≤ r3 ∧ r3 ≤ 100)
    (h4 : 60 ≤ r4 ∧ r4 ≤ 100)
    (h5 : 60 ≤ r5 ∧ r5 ≤ 100)
    (h6 : 60 ≤ r6 ∧ r6 ≤ 100) :
    gate69SupermodularBps r1 r2 r3 r4 r5 r6 = gate69ValidCoreBps r1 r2 r3 r4 r5 r6 := by
  unfold gate69SupermodularBps
  have c1 : (r1 < 0 || r1 > 100 || r2 < 0 || r2 > 100 || r3 < 0 || r3 > 100 ||
             r4 < 0 || r4 > 100 || r5 < 0 || r5 > 100 || r6 < 0 || r6 > 100) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have c2 : (r1 < 60 || r2 < 60 || r3 < 60 || r4 < 60 || r5 < 60 || r6 < 60) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  simp [c1, c2]

/-- T20: Boundary cliff between ring veto (59) and minimum acceptance (60) is 34000 bps, and max score is 68400 bps. -/
theorem gate69_6ring_cliff_and_ceiling :
    gate69SupermodularBps 59 100 100 100 100 100 = -28000 ∧
    gate69SupermodularBps 60 60 60 60 60 60 = 6000 ∧
    gate69SupermodularBps 100 100 100 100 100 100 = 68400 ∧
    gate69SupermodularBps 60 60 60 60 60 60 - gate69SupermodularBps 59 100 100 100 100 100 = 34000 := by
  decide

/-- T21: Strict unit-step monotonicity (>= +180 bps) in ring 1 across [60..99] x [60..100]^5. -/
theorem gate69_6ring_unit_step_ge_180
    (r1 r2 r3 r4 r5 r6 : Int)
    (h1 : 60 ≤ r1 ∧ r1 ≤ 99)
    (h2 : 60 ≤ r2 ∧ r2 ≤ 100)
    (h3 : 60 ≤ r3 ∧ r3 ≤ 100)
    (h4 : 60 ≤ r4 ∧ r4 ≤ 100)
    (h5 : 60 ≤ r5 ∧ r5 ≤ 100)
    (h6 : 60 ≤ r6 ∧ r6 ≤ 100) :
    180 ≤ gate69SupermodularBps (r1 + 1) r2 r3 r4 r5 r6 - gate69SupermodularBps r1 r2 r3 r4 r5 r6 := by
  rw [gate69SupermodularBps_eq_core (r1 + 1) r2 r3 r4 r5 r6 ⟨by omega, by omega⟩ h2 h3 h4 h5 h6]
  rw [gate69SupermodularBps_eq_core r1 r2 r3 r4 r5 r6 ⟨h1.1, by omega⟩ h2 h3 h4 h5 h6]
  unfold gate69ValidCoreBps
  dsimp only
  have hr : r1 + 1 - 60 = (r1 - 60) + 1 := by omega
  rw [hr]
  simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
  omega

/-- T22: Exact cyclic mixed second difference (discrete Hessian) on adjacent rings (r1, r2) equals +2 bps. -/
theorem gate69_6ring_cyclic_supermodular_hessian_eq_2
    (r1 r2 r3 r4 r5 r6 : Int)
    (h1 : 60 ≤ r1 ∧ r1 ≤ 99)
    (h2 : 60 ≤ r2 ∧ r2 ≤ 99)
    (h3 : 60 ≤ r3 ∧ r3 ≤ 100)
    (h4 : 60 ≤ r4 ∧ r4 ≤ 100)
    (h5 : 60 ≤ r5 ∧ r5 ≤ 100)
    (h6 : 60 ≤ r6 ∧ r6 ≤ 100) :
    gate69SupermodularBps (r1 + 1) (r2 + 1) r3 r4 r5 r6 -
    gate69SupermodularBps (r1 + 1) r2 r3 r4 r5 r6 -
    gate69SupermodularBps r1 (r2 + 1) r3 r4 r5 r6 +
    gate69SupermodularBps r1 r2 r3 r4 r5 r6 = 2 := by
  rw [gate69SupermodularBps_eq_core (r1 + 1) (r2 + 1) r3 r4 r5 r6 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h3 h4 h5 h6]
  rw [gate69SupermodularBps_eq_core (r1 + 1) r2 r3 r4 r5 r6 ⟨by omega, by omega⟩ ⟨h2.1, by omega⟩ h3 h4 h5 h6]
  rw [gate69SupermodularBps_eq_core r1 (r2 + 1) r3 r4 r5 r6 ⟨h1.1, by omega⟩ ⟨by omega, by omega⟩ h3 h4 h5 h6]
  rw [gate69SupermodularBps_eq_core r1 r2 r3 r4 r5 r6 ⟨h1.1, by omega⟩ ⟨h2.1, by omega⟩ h3 h4 h5 h6]
  unfold gate69ValidCoreBps
  dsimp only
  have hr1 : r1 + 1 - 60 = (r1 - 60) + 1 := by omega
  have hr2 : r2 + 1 - 60 = (r2 - 60) + 1 := by omega
  rw [hr1, hr2]
  simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
  omega

#print axioms int_sq_nonneg
#print axioms g69_d2_relu_cosine_violates_psd
#print axioms g69_d2_true_gram2d_is_psd
#print axioms g69_d2_schur_entry_tensor_identity
#print axioms g69_d2_schur_squared_is_psd
#print axioms incumbent_residual_restores_orthogonality
#print axioms pruneBlock_idempotent
#print axioms g69_d4_post_terminator_sybil_invariance
#print axioms g69_d4_dead_if_false_stripped
#print axioms g69_d1_schema_or_chr36_forces_exit6
#print axioms g69_d3_empty_stub_rejected
#print axioms g69_d5_hygiene_violation_rejected
#print axioms gate69_v2_accept_soundness
#print axioms gate69_v2_strict_deadcode_exit5
#print axioms alpess_hinge_boundary_continuity
#print axioms alpess_hinge_monotone
#print axioms alpess_prevented_51km_jump_exact_6000_cents
#print axioms alpess_live_pg17_108_shipments_exact_546480_cents
#print axioms alpess_split_leg_subadditive_when_base_ge_rd
#print axioms alpess_split_leg_arbitrage_witness_1000_cents
#print axioms gate69SupermodularBps_eq_core
#print axioms gate69_6ring_cliff_and_ceiling
#print axioms gate69_6ring_unit_step_ge_180
#print axioms gate69_6ring_cyclic_supermodular_hessian_eq_2

end ProofGateG69SarifActionSoundness
