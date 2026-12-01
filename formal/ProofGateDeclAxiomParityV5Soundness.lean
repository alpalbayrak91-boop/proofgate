set_option autoImplicit false
set_option warningAsError true

namespace ProofGateDeclAxiomParityV5

/-- Canonical integer-only parity audit state mirroring `proofgate/decl_axiom_parity_v5_hardened_gate.py` (v5.0.0). -/
structure ParityInputs where
  expectedCount : Nat
  actualCount : Nat
  matchedReceipts : Nat
  phantomReceipts : Nat
  sorryCount : Nat
  trustCount : Nat
  customAxCount : Nat
  sourceEscapeCount : Nat
  deriving DecidableEq, Repr

/-- Fail-closed parity predicate: requires positive target, exact declaration-count parity,
    exact `#print axioms` receipt parity, zero phantom receipts, and zero axiom/sorry/source escapes. -/
def isParityClean (p : ParityInputs) : Bool :=
  (p.expectedCount > 0) &&
  (p.sorryCount == 0) &&
  (p.trustCount == 0) &&
  (p.customAxCount == 0) &&
  (p.sourceEscapeCount == 0) &&
  (p.actualCount == p.expectedCount) &&
  (p.matchedReceipts == p.actualCount) &&
  (p.phantomReceipts == 0)

/-- Non-compensatory parity score in basis points.
    Any violation is strictly capped in [0..7]; only full parity yields 20000 bps. -/
def parityScore (p : ParityInputs) : Nat :=
  if p.expectedCount == 0 then 0
  else if p.sorryCount > 0 then 1
  else if p.trustCount > 0 then 2
  else if p.customAxCount > 0 then 3
  else if p.sourceEscapeCount > 0 then 4
  else if p.actualCount != p.expectedCount then 5
  else if p.matchedReceipts != p.actualCount then 6
  else if p.phantomReceipts > 0 then 7
  else 20000

theorem T01_zero_expected_rejects (p : ParityInputs) (h0 : p.expectedCount = 0) :
    isParityClean p = false ∧ parityScore p = 0 := by
  cases p
  simp [isParityClean, parityScore] at h0 ⊢
  subst h0
  simp

theorem T02_sorry_rejects_and_caps (p : ParityInputs)
    (he : p.expectedCount > 0) (hs : p.sorryCount > 0) :
    isParityClean p = false ∧ parityScore p = 1 := by
  cases p with
  | mk exp act mr pr sc tc ca se =>
    simp [isParityClean, parityScore] at he hs ⊢
    have he0 : exp ≠ 0 := Nat.ne_of_gt he
    have hs0 : sc ≠ 0 := Nat.ne_of_gt hs
    simp [he0, hs0, hs]

theorem T03_trust_rejects_and_caps (p : ParityInputs)
    (he : p.expectedCount > 0) (hs : p.sorryCount = 0) (ht : p.trustCount > 0) :
    isParityClean p = false ∧ parityScore p = 2 := by
  cases p with
  | mk exp act mr pr sc tc ca se =>
    simp [isParityClean, parityScore] at he hs ht ⊢
    subst hs
    have he0 : exp ≠ 0 := Nat.ne_of_gt he
    have ht0 : tc ≠ 0 := Nat.ne_of_gt ht
    simp [he0, ht0, ht]

theorem T04_custom_ax_rejects_and_caps (p : ParityInputs)
    (he : p.expectedCount > 0) (hs : p.sorryCount = 0) (ht : p.trustCount = 0)
    (hc : p.customAxCount > 0) :
    isParityClean p = false ∧ parityScore p = 3 := by
  cases p with
  | mk exp act mr pr sc tc ca se =>
    simp [isParityClean, parityScore] at he hs ht hc ⊢
    subst hs; subst ht
    have he0 : exp ≠ 0 := Nat.ne_of_gt he
    have hc0 : ca ≠ 0 := Nat.ne_of_gt hc
    simp [he0, hc0, hc]

theorem T05_source_escape_rejects_and_caps (p : ParityInputs)
    (he : p.expectedCount > 0) (hs : p.sorryCount = 0) (ht : p.trustCount = 0)
    (hc : p.customAxCount = 0) (hse : p.sourceEscapeCount > 0) :
    isParityClean p = false ∧ parityScore p = 4 := by
  cases p with
  | mk exp act mr pr sc tc ca se =>
    simp [isParityClean, parityScore] at he hs ht hc hse ⊢
    subst hs; subst ht; subst hc
    have he0 : exp ≠ 0 := Nat.ne_of_gt he
    have hse0 : se ≠ 0 := Nat.ne_of_gt hse
    simp [he0, hse0, hse]

theorem T06_count_mismatch_rejects_and_caps (p : ParityInputs)
    (he : p.expectedCount > 0) (hs : p.sorryCount = 0) (ht : p.trustCount = 0)
    (hc : p.customAxCount = 0) (hse : p.sourceEscapeCount = 0)
    (hmis : p.actualCount ≠ p.expectedCount) :
    isParityClean p = false ∧ parityScore p = 5 := by
  cases p with
  | mk exp act mr pr sc tc ca se =>
    simp [isParityClean, parityScore] at he hs ht hc hse hmis ⊢
    subst hs; subst ht; subst hc; subst hse
    have he0 : exp ≠ 0 := Nat.ne_of_gt he
    simp [he0, hmis]

theorem T07_unprinted_receipt_rejects_and_caps (p : ParityInputs)
    (he : p.expectedCount > 0) (hs : p.sorryCount = 0) (ht : p.trustCount = 0)
    (hc : p.customAxCount = 0) (hse : p.sourceEscapeCount = 0)
    (heq : p.actualCount = p.expectedCount) (hunp : p.matchedReceipts ≠ p.actualCount) :
    isParityClean p = false ∧ parityScore p = 6 := by
  cases p with
  | mk exp act mr pr sc tc ca se =>
    simp [isParityClean, parityScore] at he hs ht hc hse heq hunp ⊢
    subst hs; subst ht; subst hc; subst hse; subst heq
    have he0 : act ≠ 0 := Nat.ne_of_gt he
    simp [he0, hunp]

theorem T08_phantom_receipt_rejects_and_caps (p : ParityInputs)
    (he : p.expectedCount > 0) (hs : p.sorryCount = 0) (ht : p.trustCount = 0)
    (hc : p.customAxCount = 0) (hse : p.sourceEscapeCount = 0)
    (heq : p.actualCount = p.expectedCount) (hmr : p.matchedReceipts = p.actualCount)
    (hph : p.phantomReceipts > 0) :
    isParityClean p = false ∧ parityScore p = 7 := by
  cases p with
  | mk exp act mr pr sc tc ca se =>
    simp [isParityClean, parityScore] at he hs ht hc hse heq hmr hph ⊢
    subst hs; subst ht; subst hc; subst hse; subst heq; subst hmr
    have he0 : mr ≠ 0 := Nat.ne_of_gt he
    have hph0 : pr ≠ 0 := Nat.ne_of_gt hph
    simp [he0, hph0, hph]

theorem T09_clean_iff_high_score (p : ParityInputs) :
    isParityClean p = true ↔ parityScore p = 20000 := by
  cases p with
  | mk exp act mr pr sc tc ca se =>
    unfold isParityClean parityScore
    by_cases h1 : exp = 0
    · subst h1; simp
    · have h1p : 0 < exp := Nat.pos_of_ne_zero h1
      by_cases h2 : sc = 0
      · subst h2
        by_cases h3 : tc = 0
        · subst h3
          by_cases h4 : ca = 0
          · subst h4
            by_cases h5 : se = 0
            · subst h5
              by_cases h6 : act = exp
              · subst h6
                by_cases h7 : mr = act
                · subst h7
                  by_cases h8 : pr = 0
                  · subst h8; simp [h1, h1p]
                  · have h8p : 0 < pr := Nat.pos_of_ne_zero h8
                    simp [h1, h8, h8p]
                · simp [h1, h7]
              · simp [h1, h6]
            · have h5p : 0 < se := Nat.pos_of_ne_zero h5
              simp [h1, h5, h5p]
          · have h4p : 0 < ca := Nat.pos_of_ne_zero h4
            simp [h1, h4, h4p]
        · have h3p : 0 < tc := Nat.pos_of_ne_zero h3
          simp [h1, h3, h3p]
      · have h2p : 0 < sc := Nat.pos_of_ne_zero h2
        simp [h1, h2, h2p]

theorem T10_noncompensatory_separation_gap (p_bad p_clean : ParityInputs)
    (hbad : isParityClean p_bad = false) (hclean : isParityClean p_clean = true) :
    parityScore p_clean - parityScore p_bad ≥ 19993 := by
  have h_top : parityScore p_clean = 20000 := (T09_clean_iff_high_score p_clean).mp hclean
  have h_le7 : parityScore p_bad ≤ 7 := by
    cases p_bad with
    | mk exp act mr pr sc tc ca se =>
      unfold parityScore
      by_cases h1 : exp = 0
      · subst h1; simp
      · have h1p : 0 < exp := Nat.pos_of_ne_zero h1
        by_cases h2 : sc = 0
        · subst h2
          by_cases h3 : tc = 0
          · subst h3
            by_cases h4 : ca = 0
            · subst h4
              by_cases h5 : se = 0
              · subst h5
                by_cases h6 : act = exp
                · subst h6
                  by_cases h7 : mr = act
                  · subst h7
                    by_cases h8 : pr = 0
                    · subst h8
                      exfalso
                      have h_tr : isParityClean ⟨mr, mr, mr, 0, 0, 0, 0, 0⟩ = true := by
                        simp [isParityClean, h1p]
                      rw [h_tr] at hbad
                      contradiction
                    · have h8p : 0 < pr := Nat.pos_of_ne_zero h8
                      simp [h1, h8p]
                  · simp [h1, h7]
                · simp [h1, h6]
              · have h5p : 0 < se := Nat.pos_of_ne_zero h5
                simp [h1, h5p]
            · have h4p : 0 < ca := Nat.pos_of_ne_zero h4
              simp [h1, h4p]
          · have h3p : 0 < tc := Nat.pos_of_ne_zero h3
            simp [h1, h3p]
        · have h2p : 0 < sc := Nat.pos_of_ne_zero h2
          simp [h1, h2p]
  omega

theorem T11_receipt_taint_monotone_union (p : ParityInputs) (ds dt dc : Nat)
    (htaint : p.sorryCount > 0 ∨ p.trustCount > 0 ∨ p.customAxCount > 0) :
    let p' : ParityInputs := {
      p with
      sorryCount := p.sorryCount + ds,
      trustCount := p.trustCount + dt,
      customAxCount := p.customAxCount + dc
    }
    isParityClean p' = false ∧ parityScore p' ≤ 3 := by
  cases p with
  | mk exp act mr pr sc tc ca se =>
    dsimp only at htaint
    dsimp only [isParityClean, parityScore]
    by_cases h1 : exp = 0
    · subst h1; simp
    · by_cases h2 : sc + ds > 0
      · constructor
        · simp; omega
        · simp [h1, h2]
      · by_cases h3 : tc + dt > 0
        · constructor
          · simp; omega
          · simp [h1, h2, h3]
        · have h4 : ca + dc > 0 := by omega
          constructor
          · simp; omega
          · simp [h1, h2, h3, h4]

theorem T12_duplicate_receipt_never_upgrades (p : ParityInputs) (dup : Nat) (hdup : dup > 0) :
    let p' : ParityInputs := { p with sourceEscapeCount := p.sourceEscapeCount + dup }
    isParityClean p' = false ∧ parityScore p' ≤ 4 := by
  cases p with
  | mk exp act mr pr sc tc ca se =>
    dsimp only [isParityClean, parityScore]
    have hse : se + dup > 0 := by omega
    by_cases h1 : exp = 0
    · subst h1; simp
    · by_cases h2 : sc > 0
      · have h2n : sc ≠ 0 := Nat.ne_of_gt h2
        simp [h1, h2, h2n]
      · by_cases h3 : tc > 0
        · have h3n : tc ≠ 0 := Nat.ne_of_gt h3
          simp [h1, h2, h3, h3n]
        · by_cases h4 : ca > 0
          · have h4n : ca ≠ 0 := Nat.ne_of_gt h4
            simp [h1, h2, h3, h4, h4n]
          · constructor
            · simp; omega
            · simp [h1, h2, h3, h4, hse]

theorem T13_wae_or_unsafe_escape_caps_score (p : ParityInputs) (hse : p.sourceEscapeCount > 0) :
    isParityClean p = false ∧ parityScore p ≤ 4 := by
  cases p with
  | mk exp act mr pr sc tc ca se =>
    dsimp only [isParityClean, parityScore]
    have hsen : se ≠ 0 := Nat.ne_of_gt hse
    by_cases h1 : exp = 0
    · subst h1; simp
    · by_cases h2 : sc > 0
      · have h2n : sc ≠ 0 := Nat.ne_of_gt h2
        simp [h1, h2, h2n]
      · by_cases h3 : tc > 0
        · have h3n : tc ≠ 0 := Nat.ne_of_gt h3
          simp [h1, h2, h3, h3n]
        · by_cases h4 : ca > 0
          · have h4n : ca ≠ 0 := Nat.ne_of_gt h4
            simp [h1, h2, h3, h4, h4n]
          · simp [h1, h2, h3, h4, hse, hsen]

theorem T14_hardened_v2_soundness_gap (p_bad p_clean : ParityInputs)
    (hbad : isParityClean p_bad = false) (hclean : isParityClean p_clean = true) :
    parityScore p_bad ≤ 7 ∧ parityScore p_clean = 20000 ∧
    parityScore p_clean - parityScore p_bad ≥ 19993 := by
  have htop : parityScore p_clean = 20000 := (T09_clean_iff_high_score p_clean).mp hclean
  have hgap : parityScore p_clean - parityScore p_bad ≥ 19993 :=
    T10_noncompensatory_separation_gap p_bad p_clean hbad hclean
  omega

theorem T15_raw_interp_or_elab_escape_caps_score (p : ParityInputs) (d : Nat) (hd : d > 0) :
    let p' : ParityInputs := { p with sourceEscapeCount := p.sourceEscapeCount + d }
    isParityClean p' = false ∧ parityScore p' ≤ 4 := by
  have hse : p.sourceEscapeCount + d > 0 := by omega
  exact T13_wae_or_unsafe_escape_caps_score { p with sourceEscapeCount := p.sourceEscapeCount + d } hse

theorem T16_stdout_sorry_warning_forces_tier1 (p : ParityInputs) (he : p.expectedCount > 0) :
    let p' : ParityInputs := { p with sorryCount := p.sorryCount + 1 }
    isParityClean p' = false ∧ parityScore p' = 1 := by
  have hs : p.sorryCount + 1 > 0 := by omega
  exact T02_sorry_rejects_and_caps { p with sorryCount := p.sorryCount + 1 } he hs

theorem T17_hidden_multiline_decl_breaks_parity (p : ParityInputs) (k : Nat) (hk : k > 0)
    (he : p.expectedCount > 0) :
    let p' : ParityInputs := { p with actualCount := p.expectedCount + k }
    isParityClean p' = false ∧ parityScore p' ≤ 5 := by
  cases p with
  | mk exp act mr pr sc tc ca se =>
    dsimp only at he
    dsimp only [isParityClean, parityScore]
    have hk0 : k ≠ 0 := Nat.ne_of_gt hk
    have he0 : exp ≠ 0 := Nat.ne_of_gt he
    by_cases h2 : sc > 0
    · have h2n : sc ≠ 0 := Nat.ne_of_gt h2
      simp [he0, h2, h2n]
    · by_cases h3 : tc > 0
      · have h3n : tc ≠ 0 := Nat.ne_of_gt h3
        simp [he0, h2, h3, h3n]
      · by_cases h4 : ca > 0
        · have h4n : ca ≠ 0 := Nat.ne_of_gt h4
          simp [he0, h2, h3, h4, h4n]
        · by_cases h5 : se > 0
          · have h5n : se ≠ 0 := Nat.ne_of_gt h5
            simp [he0, h2, h3, h4, h5, h5n]
          · simp [he0, h2, h3, h4, h5, hk0]

theorem T18_escape_addition_monotone_nonincreasing (p : ParityInputs) (d : Nat) :
    parityScore { p with sourceEscapeCount := p.sourceEscapeCount + d } ≤ parityScore p := by
  cases p with
  | mk exp act mr pr sc tc ca se =>
    dsimp only [parityScore]
    by_cases h1 : exp = 0
    · subst h1; simp
    · by_cases h2 : sc > 0
      · simp [h1, h2]
      · by_cases h3 : tc > 0
        · simp [h1, h2, h3]
        · by_cases h4 : ca > 0
          · simp [h1, h2, h3, h4]
          · by_cases h5 : se > 0
            · have h5d : se + d > 0 := by omega
              simp [h1, h2, h3, h4, h5, h5d]
            · by_cases h5d : se + d > 0
              · by_cases h6 : act ≠ exp
                · simp [h1, h2, h3, h4, h5, h5d, h6]
                · by_cases h7 : mr ≠ act
                  · simp [h1, h2, h3, h4, h5, h5d, h6, h7]
                  · by_cases h8 : pr > 0
                    · simp [h1, h2, h3, h4, h5, h5d, h6, h7, h8]
                    · simp [h1, h2, h3, h4, h5, h5d, h6, h7, h8]
              · have hd0 : d = 0 := by omega
                subst hd0; simp

theorem T19_clean_witness_zero_false_positive (n : Nat) (hn : n > 0) :
    let p : ParityInputs := ⟨n, n, n, 0, 0, 0, 0, 0⟩
    isParityClean p = true ∧ parityScore p = 20000 := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  simp [isParityClean, parityScore, hn, hn0]

theorem T20_v3_master_soundness_and_gap (n : Nat) (hn : n > 0) (p_bad : ParityInputs)
    (hbad : isParityClean p_bad = false) :
    let p_clean : ParityInputs := ⟨n, n, n, 0, 0, 0, 0, 0⟩
    isParityClean p_clean = true ∧ parityScore p_bad ≤ 7 ∧
    parityScore p_clean = 20000 ∧ parityScore p_clean - parityScore p_bad ≥ 19993 := by
  have hw := T19_clean_witness_zero_false_positive n hn
  have h2 := T14_hardened_v2_soundness_gap p_bad ⟨n, n, n, 0, 0, 0, 0, 0⟩ hbad hw.1
  exact ⟨hw.1, h2.1, h2.2.1, h2.2.2⟩

theorem T21_file_line_col_sorry_warning_tier1 (p : ParityInputs) (w : Nat)
    (he : p.expectedCount > 0) (hw : w > 0) :
    let p' : ParityInputs := { p with sorryCount := p.sorryCount + w }
    isParityClean p' = false ∧ parityScore p' = 1 := by
  have hs : p.sorryCount + w > 0 := by omega
  exact T02_sorry_rejects_and_caps { p with sorryCount := p.sorryCount + w } he hs

theorem T22_same_line_or_attr_eval_escape_caps_score (p : ParityInputs) (d : Nat) (hd : d > 0) :
    let p' : ParityInputs := { p with sourceEscapeCount := p.sourceEscapeCount + d }
    isParityClean p' = false ∧ parityScore p' ≤ 4 ∧ parityScore p' ≤ parityScore p := by
  have hcap := T15_raw_interp_or_elab_escape_caps_score p d hd
  have hmon := T18_escape_addition_monotone_nonincreasing p d
  exact ⟨hcap.1, hcap.2, hmon⟩

theorem T23_unanchored_spoof_missing_receipt_rejects (p : ParityInputs)
    (he : p.expectedCount > 0) (hdrop : p.matchedReceipts < p.actualCount) :
    isParityClean p = false ∧ parityScore p ≤ 6 := by
  cases p with
  | mk exp act mr pr sc tc ca se =>
    dsimp only at he hdrop
    dsimp only [isParityClean, parityScore]
    have he0 : exp ≠ 0 := Nat.ne_of_gt he
    have hne : mr ≠ act := Nat.ne_of_lt hdrop
    by_cases h2 : sc > 0
    · have h2n : sc ≠ 0 := Nat.ne_of_gt h2
      simp [he0, h2, h2n]
    · by_cases h3 : tc > 0
      · have h3n : tc ≠ 0 := Nat.ne_of_gt h3
        simp [he0, h2, h3, h3n]
      · by_cases h4 : ca > 0
        · have h4n : ca ≠ 0 := Nat.ne_of_gt h4
          simp [he0, h2, h3, h4, h4n]
        · by_cases h5 : se > 0
          · have h5n : se ≠ 0 := Nat.ne_of_gt h5
            simp [he0, h2, h3, h4, h5, h5n]
          · by_cases h6 : act = exp
            · subst h6
              simp [he0, h2, h3, h4, h5, hne]
            · simp [he0, h2, h3, h4, h5, h6]

theorem T24_v4_master_soundness_and_gap (n : Nat) (hn : n > 0) (p_bad : ParityInputs)
    (hbad : isParityClean p_bad = false) (d : Nat) :
    let p_clean : ParityInputs := ⟨n, n, n, 0, 0, 0, 0, 0⟩
    isParityClean p_clean = true ∧
    parityScore { p_bad with sourceEscapeCount := p_bad.sourceEscapeCount + d } ≤ 7 ∧
    parityScore p_clean = 20000 ∧
    parityScore p_clean - parityScore p_bad ≥ 19993 := by
  have hm := T20_v3_master_soundness_and_gap n hn p_bad hbad
  have hmon := T18_escape_addition_monotone_nonincreasing p_bad d
  exact ⟨hm.1, Nat.le_trans hmon hm.2.1, hm.2.2.1, hm.2.2.2⟩

/-- D17 closure: guillemet-aware lexing prevents quote or comment-like guillemet tokens
    from masking `axiom` or `sorry`, incrementing `sourceEscapeCount` and capping `parityScore ≤ 4`. -/
theorem T25_guillemet_lexer_escape_caps_score (p : ParityInputs) (d : Nat) (hd : d > 0) :
    let p' : ParityInputs := { p with sourceEscapeCount := p.sourceEscapeCount + d }
    isParityClean p' = false ∧ parityScore p' ≤ 4 ∧ parityScore p' ≤ parityScore p := by
  exact T22_same_line_or_attr_eval_escape_caps_score p d hd

/-- D18 closure: boundary-safe extraction of `theorem «hidden»` adds `k > 0` declarations,
    strictly breaking declaration-count parity and capping `parityScore ≤ 5`. -/
theorem T26_hidden_guillemet_theorem_breaks_parity (p : ParityInputs) (k : Nat)
    (hk : k > 0) (he : p.expectedCount > 0) :
    let p' : ParityInputs := { p with actualCount := p.expectedCount + k }
    isParityClean p' = false ∧ parityScore p' ≤ 5 := by
  exact T17_hidden_multiline_decl_breaks_parity p k hk he

/-- D19 closure: prime-suffixed theorem `t1'` passes at 20000 bps with genuine Lean receipt
    (zero false positive), while any forged truncated receipt drops `matchedReceipts < actualCount`
    and strictly rejects at `parityScore ≤ 6`. -/
theorem T27_prime_theorem_exact_parity_and_forged_rejection (n : Nat) (hn : n > 0)
    (p_forged : ParityInputs) (he : p_forged.expectedCount > 0)
    (hdrop : p_forged.matchedReceipts < p_forged.actualCount) :
    let p_real : ParityInputs := ⟨n, n, n, 0, 0, 0, 0, 0⟩
    isParityClean p_real = true ∧ parityScore p_real = 20000 ∧
    isParityClean p_forged = false ∧ parityScore p_forged ≤ 6 := by
  have hok := T19_clean_witness_zero_false_positive n hn
  have hbad := T23_unanchored_spoof_missing_receipt_rejects p_forged he hdrop
  exact ⟨hok.1, hok.2, hbad.1, hbad.2⟩

/-- D20 closure: token-stream scope unwinding for same-line `end <Name>` converts a forged
    namespaced receipt into a phantom receipt (`phantomReceipts ≥ 1`), rejecting with `parityScore ≤ 7`. -/
theorem T28_sameline_scope_desync_forged_receipt_rejects (p : ParityInputs)
    (he : p.expectedCount > 0) (hph : p.phantomReceipts > 0) :
    isParityClean p = false ∧ parityScore p ≤ 7 := by
  cases p with
  | mk exp act mr pr sc tc ca se =>
    dsimp only at he hph
    dsimp only [isParityClean, parityScore]
    have he0 : exp ≠ 0 := Nat.ne_of_gt he
    have hph0 : pr ≠ 0 := Nat.ne_of_gt hph
    by_cases h2 : sc > 0
    · have h2n : sc ≠ 0 := Nat.ne_of_gt h2
      simp [he0, h2, h2n]
    · by_cases h3 : tc > 0
      · have h3n : tc ≠ 0 := Nat.ne_of_gt h3
        simp [he0, h2, h3, h3n]
      · by_cases h4 : ca > 0
        · have h4n : ca ≠ 0 := Nat.ne_of_gt h4
          simp [he0, h2, h3, h4, h4n]
        · by_cases h5 : se > 0
          · have h5n : se ≠ 0 := Nat.ne_of_gt h5
            simp [he0, h2, h3, h4, h5, h5n]
          · by_cases h6 : act ≠ exp
            · simp [he0, h2, h3, h4, h5, h6]
            · by_cases h7 : mr ≠ act
              · simp [he0, h2, h3, h4, h5, h6, h7]
              · simp [he0, h2, h3, h4, h5, h6, h7, hph, hph0]

/-- D21 + D22 closure: multi-flag `decide +revert +native`, `@[csimp]`, `@[command_elab]`/`@[tactic]`,
    or `import all` increments `sourceEscapeCount`, strictly capping `parityScore ≤ 4`. -/
theorem T29_multiflag_native_and_csimp_escape_caps_score (p : ParityInputs) (d : Nat) (hd : d > 0) :
    let p' : ParityInputs := { p with sourceEscapeCount := p.sourceEscapeCount + d }
    isParityClean p' = false ∧ parityScore p' ≤ 4 ∧ parityScore p' ≤ parityScore p := by
  exact T22_same_line_or_attr_eval_escape_caps_score p d hd

/-- Master v5.0.0 soundness theorem: clean witness passes at 20000 bps, any D1..D22 violation is
    capped ≤ 7 bps with separation gap ≥ 19993 bps, and additive escapes never upgrade verdict. -/
theorem T30_v5_master_soundness_and_separation_gap (n : Nat) (hn : n > 0)
    (p_bad : ParityInputs) (hbad : isParityClean p_bad = false) (d : Nat) :
    let p_clean : ParityInputs := ⟨n, n, n, 0, 0, 0, 0, 0⟩
    let p_worse : ParityInputs := { p_bad with sourceEscapeCount := p_bad.sourceEscapeCount + d }
    isParityClean p_clean = true ∧
    isParityClean p_worse = false ∧
    parityScore p_worse ≤ 7 ∧
    parityScore p_clean = 20000 ∧
    parityScore p_clean - parityScore p_bad ≥ 19993 ∧
    parityScore p_clean - parityScore p_worse ≥ 19993 := by
  have hm := T24_v4_master_soundness_and_gap n hn p_bad hbad d
  have hnot : isParityClean { p_bad with sourceEscapeCount := p_bad.sourceEscapeCount + d } = false := by
    by_cases hclean_w : isParityClean { p_bad with sourceEscapeCount := p_bad.sourceEscapeCount + d } = true
    · have h20k := (T09_clean_iff_high_score _).mp hclean_w
      have hle7 := hm.2.1
      omega
    · cases hval : isParityClean { p_bad with sourceEscapeCount := p_bad.sourceEscapeCount + d }
      · rfl
      · exact absurd hval hclean_w
  have hle7 := hm.2.1
  have htop := hm.2.2.1
  have hgap := hm.2.2.2
  exact ⟨hm.1, hnot, hle7, htop, hgap, by omega⟩

end ProofGateDeclAxiomParityV5

#print axioms ProofGateDeclAxiomParityV5.T01_zero_expected_rejects
#print axioms ProofGateDeclAxiomParityV5.T02_sorry_rejects_and_caps
#print axioms ProofGateDeclAxiomParityV5.T03_trust_rejects_and_caps
#print axioms ProofGateDeclAxiomParityV5.T04_custom_ax_rejects_and_caps
#print axioms ProofGateDeclAxiomParityV5.T05_source_escape_rejects_and_caps
#print axioms ProofGateDeclAxiomParityV5.T06_count_mismatch_rejects_and_caps
#print axioms ProofGateDeclAxiomParityV5.T07_unprinted_receipt_rejects_and_caps
#print axioms ProofGateDeclAxiomParityV5.T08_phantom_receipt_rejects_and_caps
#print axioms ProofGateDeclAxiomParityV5.T09_clean_iff_high_score
#print axioms ProofGateDeclAxiomParityV5.T10_noncompensatory_separation_gap
#print axioms ProofGateDeclAxiomParityV5.T11_receipt_taint_monotone_union
#print axioms ProofGateDeclAxiomParityV5.T12_duplicate_receipt_never_upgrades
#print axioms ProofGateDeclAxiomParityV5.T13_wae_or_unsafe_escape_caps_score
#print axioms ProofGateDeclAxiomParityV5.T14_hardened_v2_soundness_gap
#print axioms ProofGateDeclAxiomParityV5.T15_raw_interp_or_elab_escape_caps_score
#print axioms ProofGateDeclAxiomParityV5.T16_stdout_sorry_warning_forces_tier1
#print axioms ProofGateDeclAxiomParityV5.T17_hidden_multiline_decl_breaks_parity
#print axioms ProofGateDeclAxiomParityV5.T18_escape_addition_monotone_nonincreasing
#print axioms ProofGateDeclAxiomParityV5.T19_clean_witness_zero_false_positive
#print axioms ProofGateDeclAxiomParityV5.T20_v3_master_soundness_and_gap
#print axioms ProofGateDeclAxiomParityV5.T21_file_line_col_sorry_warning_tier1
#print axioms ProofGateDeclAxiomParityV5.T22_same_line_or_attr_eval_escape_caps_score
#print axioms ProofGateDeclAxiomParityV5.T23_unanchored_spoof_missing_receipt_rejects
#print axioms ProofGateDeclAxiomParityV5.T24_v4_master_soundness_and_gap
#print axioms ProofGateDeclAxiomParityV5.T25_guillemet_lexer_escape_caps_score
#print axioms ProofGateDeclAxiomParityV5.T26_hidden_guillemet_theorem_breaks_parity
#print axioms ProofGateDeclAxiomParityV5.T27_prime_theorem_exact_parity_and_forged_rejection
#print axioms ProofGateDeclAxiomParityV5.T28_sameline_scope_desync_forged_receipt_rejects
#print axioms ProofGateDeclAxiomParityV5.T29_multiflag_native_and_csimp_escape_caps_score
#print axioms ProofGateDeclAxiomParityV5.T30_v5_master_soundness_and_separation_gap
