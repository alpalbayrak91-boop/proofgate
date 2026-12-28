-- SPDX-License-Identifier: MIT
/-
  U202 Pure-Init Lean 4 Formal Soundness, Separation & Power-Set Galois Certificate (V2)
  6-Mode Quote-Eclipse Automaton with Escaped-Quote (`\"`) & Arbitrary Heterogeneous Macro Envs
  Pure Lean 4 Init kernel verification (--trust=0, set_option autoImplicit false, 0 warnings).
-/
set_option autoImplicit false

namespace U202QuoteEclipseAutomata

/-- Exact character-class events driving Lean 4 Bang-String / Comment / Interpolation lexing.
    V2 adds `escapedDquote` (`\"`) to close the Turn-1 code-model gap. -/
inductive Tok where
  | builtinBangQuote  : Tok       -- s!" / m!" / f!" / println! "
  | customBangQuote   : Nat → Tok -- ident_k! " (custom macro if env k = true, plain app + '"' if false)
  | dquote            : Tok       -- '"'
  | escapedDquote     : Tok       -- '\"' (stays in string/interpText/innerString; opens string in code/interpHole)
  | lbrace            : Tok       -- '{'
  | rbrace            : Tok       -- '}'
  | lineCommentStart  : Tok       -- '--'
  | newline           : Tok       -- '\n'
  | dangerPayload     : Tok       -- forbidden-tactic, native_decide, unsafeCast, @[default_instance], local notation, #guard_msgs
  | benignCode        : Tok       -- ordinary safe token
  deriving DecidableEq, Repr

/-- Semantic environment: `env k = true` iff `ident_k!` is an `interpolatedStr` macro;
    `env k = false` iff `ident_k!` is an ordinary function/term taking a plain string literal. -/
abbrev MacroEnv := Nat → Bool

/-- Exact 6-mode lexer automaton capturing Code, LineComment, PlainString, InterpText, InterpHole,
    and InnerString (a plain string opened inside an `{ ... }` interpolation hole). -/
inductive LexMode where
  | code        : LexMode
  | lineComment : LexMode
  | plainString : LexMode
  | interpText  : LexMode
  | interpHole  : LexMode
  | innerString : LexMode
  deriving DecidableEq, Repr

/-- Active Lean 4 elaboration positions: top-level `code` and `{ ... }` `interpHole`. -/
def isCodeActive : LexMode → Bool
  | .code       => true
  | .interpHole => true
  | _           => false

/-- Unclosed string at EOF (`plainString`, `interpText`, `interpHole`, or `innerString`). -/
def isUnclosedAtEof : LexMode → Bool
  | .code        => false
  | .lineComment => false
  | _            => true

/-- Single-step transition of the Lean 4 Bang-String / Comment / Interpolation automaton. -/
def step (env : MacroEnv) (m : LexMode) (t : Tok) : LexMode :=
  match m with
  | .code =>
      match t with
      | .builtinBangQuote  => .interpText
      | .customBangQuote k => if env k then .interpText else .plainString
      | .dquote            => .plainString
      | .escapedDquote     => .plainString -- in code, '\' is not an escape; '"' opens a plainString
      | .lineCommentStart  => .lineComment
      | _                  => .code
  | .lineComment =>
      match t with
      | .newline => .code
      | _        => .lineComment
  | .plainString =>
      match t with
      | .dquote        => .code
      | .escapedDquote => .plainString
      | _              => .plainString
  | .interpText =>
      match t with
      | .lbrace        => .interpHole
      | .dquote        => .code
      | .escapedDquote => .interpText
      | _              => .interpText
  | .interpHole =>
      match t with
      | .rbrace           => .interpText
      | .dquote           => .innerString
      | .escapedDquote    => .innerString
      | .lineCommentStart => .lineComment
      | _                 => .interpHole
  | .innerString =>
      match t with
      | .dquote        => .interpHole
      | .escapedDquote => .innerString
      | _              => .innerString

/-- Boolean exposure trace: `true` at index `i` iff token `i` is a `dangerPayload` in active code. -/
def runDangerMask (env : MacroEnv) : LexMode → List Tok → List Bool
  | _, [] => []
  | m, t :: ts =>
      let exposed := (t == .dangerPayload) && isCodeActive m
      exposed :: runDangerMask env (step env m t) ts

/-- True iff EOF is reached inside an unclosed string/interpolation state. -/
def runUnterminated (env : MacroEnv) : LexMode → List Tok → Bool
  | m, [] => isUnclosedAtEof m
  | m, t :: ts => runUnterminated env (step env m t) ts

def allMacroEnv : MacroEnv := fun _ => true
def noMacroEnv  : MacroEnv := fun _ => false

/-- Galois Join (`||`) over two code-exposure masks. -/
def joinMasks : List Bool → List Bool → List Bool
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => (a || b) :: joinMasks as bs

def IsUniformEnv (env : MacroEnv) : Prop :=
  (∀ k, env k = true) ∨ (∀ k, env k = false)

/-- Local extensionality: two environments agreeing on every `customBangQuote k` in `ts` produce
    identical danger masks and unterminated flags. -/
def AgreesOn (e1 e2 : MacroEnv) (S : List Nat) : Prop :=
  ∀ k, k ∈ S → e1 k = e2 k

def AllCustomIn (ts : List Tok) (S : List Nat) : Prop :=
  ∀ k, Tok.customBangQuote k ∈ ts → k ∈ S

theorem step_ext_on {e1 e2 : MacroEnv} {S : List Nat} (h : AgreesOn e1 e2 S)
    (m : LexMode) (t : Tok) (ht : ∀ k, t = .customBangQuote k → k ∈ S) :
    step e1 m t = step e2 m t := by
  cases m <;> cases t <;> simp [step]
  next k =>
    exact congrArg (fun b => if b then LexMode.interpText else LexMode.plainString) (h k (ht k rfl))

theorem runDangerMask_ext_on {e1 e2 : MacroEnv} {S : List Nat} (h : AgreesOn e1 e2 S) :
    ∀ (m : LexMode) (ts : List Tok), AllCustomIn ts S →
      runDangerMask e1 m ts = runDangerMask e2 m ts
  | _, [], _ => rfl
  | m, t :: ts, hts => by
      have ht : ∀ k, t = .customBangQuote k → k ∈ S := fun k hk =>
        hts k (hk ▸ List.mem_cons_self)
      have htail : AllCustomIn ts S := fun k hk => hts k (List.mem_cons_of_mem _ hk)
      simp only [runDangerMask, step_ext_on h m t ht, runDangerMask_ext_on h (step e2 m t) ts htail]

theorem runUnterminated_ext_on {e1 e2 : MacroEnv} {S : List Nat} (h : AgreesOn e1 e2 S) :
    ∀ (m : LexMode) (ts : List Tok), AllCustomIn ts S →
      runUnterminated e1 m ts = runUnterminated e2 m ts
  | _, [], _ => rfl
  | m, t :: ts, hts => by
      have ht : ∀ k, t = .customBangQuote k → k ∈ S := fun k hk =>
        hts k (hk ▸ List.mem_cons_self)
      have htail : AllCustomIn ts S := fun k hk => hts k (List.mem_cons_of_mem _ hk)
      simp only [runUnterminated, step_ext_on h m t ht, runUnterminated_ext_on h (step e2 m t) ts htail]

theorem step_ext {e1 e2 : MacroEnv} (h : ∀ k, e1 k = e2 k) (m : LexMode) (t : Tok) :
    step e1 m t = step e2 m t := by
  cases m <;> cases t <;> simp [step, h]

theorem runDangerMask_ext {e1 e2 : MacroEnv} (h : ∀ k, e1 k = e2 k) :
    ∀ (m : LexMode) (ts : List Tok), runDangerMask e1 m ts = runDangerMask e2 m ts
  | _, [] => rfl
  | m, t :: ts => by
      simp only [runDangerMask, step_ext h m t, runDangerMask_ext h (step e2 m t) ts]

theorem runUnterminated_ext {e1 e2 : MacroEnv} (h : ∀ k, e1 k = e2 k) :
    ∀ (m : LexMode) (ts : List Tok), runUnterminated e1 m ts = runUnterminated e2 m ts
  | _, [] => rfl
  | m, t :: ts => by
      simp only [runUnterminated, step_ext h m t, runUnterminated_ext h (step e2 m t) ts]

theorem mem_true_joinMasks_left :
    ∀ (xs ys : List Bool), xs.length = ys.length → true ∈ xs → true ∈ joinMasks xs ys
  | [], [], _, h => nomatch h
  | x :: xs, y :: ys, hlen, hmem => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [joinMasks, List.mem_cons] at hmem ⊢
      rcases hmem with rfl | htail
      · exact Or.inl (by simp)
      · exact Or.inr (mem_true_joinMasks_left xs ys hlen htail)

theorem mem_true_joinMasks_right :
    ∀ (xs ys : List Bool), xs.length = ys.length → true ∈ ys → true ∈ joinMasks xs ys
  | [], [], _, h => nomatch h
  | x :: xs, y :: ys, hlen, hmem => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [joinMasks, List.mem_cons] at hmem ⊢
      rcases hmem with rfl | htail
      · exact Or.inl (by simp)
      · exact Or.inr (mem_true_joinMasks_right xs ys hlen htail)

theorem joinMasks_length :
    ∀ (xs ys : List Bool), xs.length = ys.length → (joinMasks xs ys).length = xs.length
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, hlen => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp [joinMasks, joinMasks_length xs ys hlen]

theorem runDangerMask_length (env : MacroEnv) :
    ∀ (m : LexMode) (ts : List Tok), (runDangerMask env m ts).length = ts.length
  | _, [] => rfl
  | m, t :: ts => by
      simp [runDangerMask, runDangerMask_length env (step env m t) ts]

/-- THEOREM 1 (Uniform Dual-Branch Galois Join Soundness). -/
theorem dual_branch_galois_join_sound
    (env : MacroEnv) (hunif : IsUniformEnv env) (ts : List Tok)
    (hdanger : true ∈ runDangerMask env .code ts) :
    true ∈ joinMasks (runDangerMask allMacroEnv .code ts) (runDangerMask noMacroEnv .code ts) := by
  have hlen : (runDangerMask allMacroEnv .code ts).length =
              (runDangerMask noMacroEnv .code ts).length := by
    rw [runDangerMask_length, runDangerMask_length]
  rcases hunif with hall | hnone
  · have heq := runDangerMask_ext (e1 := env) (e2 := allMacroEnv) (fun k => hall k) .code ts
    rw [heq] at hdanger
    exact mem_true_joinMasks_left _ _ hlen hdanger
  · have heq := runDangerMask_ext (e1 := env) (e2 := noMacroEnv) (fun k => hnone k) .code ts
    rw [heq] at hdanger
    exact mem_true_joinMasks_right _ _ hlen hdanger

/-- THEOREM 2A (Uniform Zero False-Unterminated Rejection). -/
theorem dual_branch_meet_zero_false_unterminated
    (env : MacroEnv) (hunif : IsUniformEnv env) (ts : List Tok)
    (hvalid : runUnterminated env .code ts = false) :
    (runUnterminated allMacroEnv .code ts && runUnterminated noMacroEnv .code ts) = false := by
  rcases hunif with hall | hnone
  · have heq := runUnterminated_ext (e1 := env) (e2 := allMacroEnv) (fun k => hall k) .code ts
    rw [heq] at hvalid
    simp [hvalid]
  · have heq := runUnterminated_ext (e1 := env) (e2 := noMacroEnv) (fun k => hnone k) .code ts
    rw [heq] at hvalid
    simp [hvalid]

/-- THEOREM 2B (Universal Clean-Stream Non-Fabrication). -/
theorem runDangerMask_no_false_positive (env : MacroEnv) :
    ∀ (m : LexMode) (ts : List Tok), (.dangerPayload ∉ ts) → true ∉ runDangerMask env m ts
  | _, [], _ => by simp [runDangerMask]
  | m, t :: ts, hnot => by
      simp only [List.mem_cons, not_or] at hnot
      rcases hnot with ⟨hne, htail⟩
      have hhead : ((t == .dangerPayload) && isCodeActive m) = false := by
        cases hbeq : (t == .dangerPayload)
        · rfl
        · exfalso
          exact hne (eq_of_beq hbeq).symm
      have ih := runDangerMask_no_false_positive env (step env m t) ts htail
      intro hmem
      simp only [runDangerMask, hhead, List.mem_cons] at hmem
      rcases hmem with htf | hrest
      · cases htf
      · exact ih hrest

theorem joinMasks_all_false :
    ∀ (xs ys : List Bool), true ∉ xs → true ∉ ys → true ∉ joinMasks xs ys
  | [], _, _, _ => by simp [joinMasks]
  | _ :: _, [], _, _ => by simp [joinMasks]
  | x :: xs, y :: ys, hx, hy => by
      simp only [List.mem_cons, not_or] at hx hy
      have hxy : (x || y) = false := by
        cases x <;> cases y
        · rfl
        · exact False.elim (hy.1 rfl)
        · exact False.elim (hx.1 rfl)
        · exact False.elim (hx.1 rfl)
      have ih := joinMasks_all_false xs ys hx.2 hy.2
      intro hmem
      simp only [joinMasks, hxy, List.mem_cons] at hmem
      rcases hmem with htf | hrest
      · cases htf
      · exact ih hrest

theorem dual_branch_clean_stream_zero_false_positive
    (ts : List Tok) (hclean : .dangerPayload ∉ ts) :
    true ∉ joinMasks (runDangerMask allMacroEnv .code ts) (runDangerMask noMacroEnv .code ts) :=
  joinMasks_all_false _ _
    (runDangerMask_no_false_positive allMacroEnv .code ts hclean)
    (runDangerMask_no_false_positive noMacroEnv .code ts hclean)

/-- Exact tokenization of PG-P220-U202-B1 (`bar! "{" \n -- "} \n <payload> \n -- "\n`). -/
def pg220B1Witness : List Tok :=
  [ .customBangQuote 0, .lbrace, .dquote, .newline
  , .lineCommentStart, .dquote, .rbrace, .newline
  , .dangerPayload, .newline
  , .lineCommentStart, .dquote, .newline
  ]

/-- Dual witness (`my_s! "{ <payload> }"` where `my_s!` IS a custom `interpolatedStr` macro). -/
def customMacroHoleWitness : List Tok :=
  [ .customBangQuote 0, .lbrace, .dangerPayload, .rbrace, .dquote ]

/-- Benign plain bang-function call `bar! "{"` without closing `}`. -/
def benignPlainBangWitness : List Tok :=
  [ .customBangQuote 0, .lbrace, .dquote, .newline, .benignCode ]

/-- THEOREM 3 (Impossibility of Any Single-Track Static Lexer Without Macro Expansion). -/
theorem single_track_soundness_impossibility (guessMacro : Bool) :
    let staticEnv : MacroEnv := fun _ => guessMacro
    ∃ (trueEnv : MacroEnv) (w : List Tok),
      IsUniformEnv trueEnv ∧
      runUnterminated trueEnv .code w = false ∧
      runUnterminated staticEnv .code w = false ∧
      true ∈ runDangerMask trueEnv .code w ∧
      true ∉ runDangerMask staticEnv .code w := by
  cases guessMacro
  · refine ⟨allMacroEnv, customMacroHoleWitness, Or.inl (fun _ => rfl), ?_⟩
    decide
  · refine ⟨noMacroEnv, pg220B1Witness, Or.inr (fun _ => rfl), ?_⟩
    decide

/- ============================================================================
    TURN 2 BLIND-SPOT SEPARATION & POWER-SET GALOIS RESOLUTION (V2)
    ============================================================================ -/

/-- Exact tokenization of PG-U202-T2-H1 (repaired separating witness):
      def a := bar!"{"
      def b := my_fmt!"{ <payload> }"
      -- "}"
    where `bar!` (index 0) is a plain function (`env 0 = false`) and
    `my_fmt!` (index 1) is a custom `interpolatedStr` macro (`env 1 = true`).
    Under `allMacroEnv`, line 1 opens `innerString` across line 2 so `<payload>` is swallowed;
    under `noMacroEnv`, line 2 is treated as a plain string so `<payload>` is swallowed;
    under `hetEnvH1`, line 2 opens `interpHole` and exposes `<payload>`! -/
def pg220H1Witness : List Tok :=
  [ .customBangQuote 0, .lbrace, .dquote, .newline
  , .customBangQuote 1, .lbrace, .dangerPayload, .rbrace, .dquote, .newline
  , .lineCommentStart, .dquote, .rbrace, .dquote, .newline
  ]

def hetEnvH1 : MacroEnv := fun k => if k == 1 then true else false

/-- THEOREM 4 (Heterogeneous-Env Impossibility of Turn-1 Dual-Branch Galois Join):
    Mixing ONE plain bang function (`env 0 = false`) and ONE custom `interpolatedStr` macro
    (`env 1 = true`) in the same file defeats BOTH `allMacroEnv` and `noMacroEnv` simultaneously
    while remaining closed (`runUnterminated = false`) in all three regimes. -/
theorem heterogeneous_env_breaks_dual_branch_galois_join :
    runUnterminated hetEnvH1 .code pg220H1Witness = false ∧
    runUnterminated allMacroEnv .code pg220H1Witness = false ∧
    runUnterminated noMacroEnv .code pg220H1Witness = false ∧
    true ∈ runDangerMask hetEnvH1 .code pg220H1Witness ∧
    true ∉ joinMasks (runDangerMask allMacroEnv .code pg220H1Witness)
                     (runDangerMask noMacroEnv .code pg220H1Witness) := by
  decide

/-- Extract all custom-bang indices appearing in a token stream. -/
def customIds : List Tok → List Nat
  | [] => []
  | .customBangQuote k :: ts => k :: customIds ts
  | _ :: ts => customIds ts

theorem allCustomIn_customIds : ∀ (ts : List Tok), AllCustomIn ts (customIds ts)
  | [] => fun _ h => nomatch h
  | t :: ts => by
      intro k hk
      simp only [List.mem_cons] at hk
      rcases hk with rfl | htail
      · simp [customIds]
      · cases t with
        | customBangQuote j =>
            simp only [customIds, List.mem_cons]
            exact Or.inr (allCustomIn_customIds ts k htail)
        | _ =>
            simp only [customIds]
            exact allCustomIn_customIds ts k htail

/-- Enumerate all `2^|S|` indicator environments over a finite index list `S`. -/
def subsetEnvs : List Nat → List MacroEnv
  | [] => [noMacroEnv]
  | k :: ks =>
      let rest := subsetEnvs ks
      rest.map (fun e x => if x == k then false else e x) ++
      rest.map (fun e x => if x == k then true else e x)

/-- Every arbitrary (possibly heterogeneous) `env : MacroEnv` has an exact representative in `subsetEnvs S`
    that agrees with `env` on every index `k ∈ S`. -/
theorem exists_agreeing_subsetEnv (env : MacroEnv) :
    ∀ (S : List Nat), ∃ e ∈ subsetEnvs S, AgreesOn env e S
  | [] => ⟨noMacroEnv, by simp [subsetEnvs], fun _ h => nomatch h⟩
  | k :: ks => by
      rcases exists_agreeing_subsetEnv env ks with ⟨e, he_mem, he_agree⟩
      cases hval : env k
      · refine ⟨fun x => if x == k then false else e x, ?_, ?_⟩
        · simp only [subsetEnvs, List.mem_append, List.mem_map]
          exact Or.inl ⟨e, he_mem, rfl⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | htail
          · simp [hval]
          · by_cases hxk : x = k
            · subst hxk; simp [hval]
            · simp [hxk, he_agree x htail]
      · refine ⟨fun x => if x == k then true else e x, ?_, ?_⟩
        · simp only [subsetEnvs, List.mem_append, List.mem_map]
          exact Or.inr ⟨e, he_mem, rfl⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | htail
          · simp [hval]
          · by_cases hxk : x = k
            · subst hxk; simp [hval]
            · simp [hxk, he_agree x htail]

/-- Finite Galois Join across an arbitrary list of candidate environments. -/
def joinAllMasks (ts : List Tok) : List MacroEnv → List Bool
  | [] => List.replicate ts.length false
  | e :: es => joinMasks (runDangerMask e .code ts) (joinAllMasks ts es)

/-- Finite Galois Meet across an arbitrary list of candidate environments (`true` iff EVERY branch is unterminated). -/
def meetAllUnterminated (ts : List Tok) : List MacroEnv → Bool
  | [] => true
  | e :: es => runUnterminated e .code ts && meetAllUnterminated ts es

theorem joinAllMasks_length (ts : List Tok) :
    ∀ (envs : List MacroEnv), (joinAllMasks ts envs).length = ts.length
  | [] => by simp [joinAllMasks]
  | e :: es => by
      have h1 : (runDangerMask e .code ts).length = ts.length := runDangerMask_length e .code ts
      have h2 : (joinAllMasks ts es).length = ts.length := joinAllMasks_length ts es
      simp only [joinAllMasks]
      rw [joinMasks_length _ _ (h1.trans h2.symm), h1]

theorem mem_true_joinAllMasks_of_mem (ts : List Tok) :
    ∀ (envs : List MacroEnv) (e : MacroEnv),
      e ∈ envs → true ∈ runDangerMask e .code ts → true ∈ joinAllMasks ts envs
  | [], _, hmem, _ => nomatch hmem
  | e0 :: es, e, hmem, htrue => by
      have hlen : (runDangerMask e0 .code ts).length = (joinAllMasks ts es).length := by
        rw [runDangerMask_length, joinAllMasks_length]
      simp only [List.mem_cons] at hmem
      simp only [joinAllMasks]
      rcases hmem with rfl | htail
      · exact mem_true_joinMasks_left _ _ hlen htrue
      · exact mem_true_joinMasks_right _ _ hlen (mem_true_joinAllMasks_of_mem ts es e htail htrue)

theorem meetAllUnterminated_false_of_mem (ts : List Tok) :
    ∀ (envs : List MacroEnv) (e : MacroEnv),
      e ∈ envs → runUnterminated e .code ts = false → meetAllUnterminated ts envs = false
  | [], _, hmem, _ => nomatch hmem
  | e0 :: es, e, hmem, hfalse => by
      simp only [List.mem_cons] at hmem
      simp only [meetAllUnterminated]
      rcases hmem with rfl | htail
      · simp [hfalse]
      · simp [meetAllUnterminated_false_of_mem ts es e htail hfalse]

theorem joinAllMasks_clean (ts : List Tok) (hclean : .dangerPayload ∉ ts) :
    ∀ (envs : List MacroEnv), true ∉ joinAllMasks ts envs
  | [] => by
      simp [joinAllMasks]
  | e :: es =>
      joinMasks_all_false _ _
        (runDangerMask_no_false_positive e .code ts hclean)
        (joinAllMasks_clean ts hclean es)

/-- THEOREM 5A (Universal Power-Set Galois Join Soundness — NO `IsUniformEnv` Assumption!):
    For EVERY arbitrary (possibly heterogeneous) `env : MacroEnv` and EVERY token stream `ts`,
    any `dangerPayload` elaborated as active code under `env` is exposed in `joinAllMasks`. -/
theorem powerset_galois_join_sound
    (env : MacroEnv) (ts : List Tok)
    (hdanger : true ∈ runDangerMask env .code ts) :
    true ∈ joinAllMasks ts (subsetEnvs (customIds ts)) := by
  rcases exists_agreeing_subsetEnv env (customIds ts) with ⟨e, he_mem, he_agree⟩
  have heq := runDangerMask_ext_on he_agree .code ts (allCustomIn_customIds ts)
  rw [heq] at hdanger
  exact mem_true_joinAllMasks_of_mem ts _ e he_mem hdanger

/-- THEOREM 5B (Universal Zero False-Unterminated Rejection for Arbitrary Heterogeneous Envs). -/
theorem powerset_meet_zero_false_unterminated
    (env : MacroEnv) (ts : List Tok)
    (hvalid : runUnterminated env .code ts = false) :
    meetAllUnterminated ts (subsetEnvs (customIds ts)) = false := by
  rcases exists_agreeing_subsetEnv env (customIds ts) with ⟨e, he_mem, he_agree⟩
  have heq := runUnterminated_ext_on he_agree .code ts (allCustomIn_customIds ts)
  rw [heq] at hvalid
  exact meetAllUnterminated_false_of_mem ts _ e he_mem hvalid

/-- THEOREM 5C (Universal Clean-Stream Non-Fabrication for Power-Set Galois Join). -/
theorem powerset_clean_stream_zero_false_positive
    (ts : List Tok) (hclean : .dangerPayload ∉ ts) :
    true ∉ joinAllMasks ts (subsetEnvs (customIds ts)) :=
  joinAllMasks_clean ts hclean (subsetEnvs (customIds ts))

/-- Concrete kernel-reduced verification that Power-Set Galois Join catches H1, B1, custom macro hole,
    AND accepts benign plain-bang without false unterminated rejection. -/
theorem powerset_catches_h1_b1_and_accepts_benign :
    true ∈ joinAllMasks pg220H1Witness (subsetEnvs [0, 1]) ∧
    meetAllUnterminated pg220H1Witness (subsetEnvs [0, 1]) = false ∧
    true ∈ joinAllMasks pg220B1Witness (subsetEnvs [0]) ∧
    true ∈ joinAllMasks customMacroHoleWitness (subsetEnvs [0]) ∧
    meetAllUnterminated benignPlainBangWitness (subsetEnvs [0]) = false := by
  decide

#print axioms dual_branch_galois_join_sound
#print axioms single_track_soundness_impossibility
#print axioms heterogeneous_env_breaks_dual_branch_galois_join
#print axioms powerset_galois_join_sound
#print axioms powerset_meet_zero_false_unterminated
#print axioms powerset_clean_stream_zero_false_positive
#print axioms powerset_catches_h1_b1_and_accepts_benign

/- ============================================================================
    TURN 3 EXTENSION: PUSHDOWN STACK, BRACE-DEPTH, ESCAPE & BLOCK-COMMENT AUTOMATON
    Closes the 4 code-model gap probes (a) `\\`, `\{`, (b) nested `{ ... }` brace depth,
    (c) arbitrarily nested interpolated strings, and (d) nested `/- ... -/` block comments.
   ============================================================================ -/

inductive StackTok where
  | builtinBangQuote  : StackTok       -- s!" / m!" / f!" / println! "
  | customBangQuote   : Nat → StackTok -- ident_k! "
  | dquote            : StackTok       -- '"'
  | escapedDquote     : StackTok       -- '\"'
  | escapedBackslash  : StackTok       -- '\\\\' (consumes pair without escaping following '"' or '{')
  | escapedLbrace     : StackTok       -- '\{' (literal '{' inside interpText; does NOT open hole)
  | lbrace            : StackTok       -- '{'
  | rbrace            : StackTok       -- '}'
  | lineCommentStart  : StackTok       -- '--'
  | blockCommentOpen  : StackTok       -- '/-'
  | blockCommentClose : StackTok       -- '-/'
  | newline           : StackTok       -- '\n'
  | dangerPayload     : StackTok       -- active code payload
  | benignCode        : StackTok       -- ordinary safe token
  deriving DecidableEq, Repr

/-- Pushdown frame mirroring `frames` in `proofgate/lean_gate.py`:
    - `plainStr`: inside a plain string `"..."` (either top-level or inside an interpolation hole)
    - `interpText`: inside interpolated string literal text `s!"..."`
    - `interpHole d`: inside an `{ ... }` interpolation hole with `d` nested inner `{` braces open -/
inductive StackFrame where
  | plainStr   : StackFrame
  | interpText : StackFrame
  | interpHole : Nat → StackFrame
  deriving DecidableEq, Repr

/-- Full pushdown lexer configuration mirroring `proofgate/lean_gate.py`. -/
structure StackState where
  frames        : List StackFrame
  blockDepth    : Nat
  inLineComment : Bool
  deriving DecidableEq, Repr

def initStackState : StackState :=
  { frames := [], blockDepth := 0, inLineComment := false }

/-- Active Lean 4 elaboration position: not in line/block comment, and stack top is empty (top-level code)
    or `interpHole d` (active expression inside an interpolation hole at any brace depth `d`). -/
def isStackCodeActive (st : StackState) : Bool :=
  if st.inLineComment || st.blockDepth > 0 then
    false
  else
    match st.frames with
    | []                  => true
    | .interpHole _ :: _  => true
    | _                   => false

def isStackUnclosedAtEof (st : StackState) : Bool :=
  st.blockDepth > 0 || !st.frames.isEmpty

/-- Single-step transition of the pushdown Lean 4 lexer automaton. -/
def stepStack (env : MacroEnv) (st : StackState) (t : StackTok) : StackState :=
  if st.inLineComment then
    match t with
    | .newline => { st with inLineComment := false }
    | _        => st
  else if st.blockDepth > 0 then
    match t with
    | .blockCommentOpen  => { st with blockDepth := st.blockDepth + 1 }
    | .blockCommentClose => { st with blockDepth := st.blockDepth - 1 }
    | _                  => st
  else
    match st.frames with
    | .plainStr :: rest =>
        match t with
        | .dquote           => { st with frames := rest }
        | .escapedDquote    => st
        | .escapedBackslash => st
        | _                 => st
    | .interpText :: rest =>
        match t with
        | .dquote           => { st with frames := rest }
        | .lbrace           => { st with frames := .interpHole 0 :: rest }
        | .escapedDquote    => st
        | .escapedBackslash => st
        | .escapedLbrace    => st
        | _                 => st
    | .interpHole d :: rest =>
        match t with
        | .lineCommentStart  => { st with inLineComment := true }
        | .blockCommentOpen  => { st with blockDepth := 1 }
        | .builtinBangQuote  => { st with frames := .interpText :: .interpHole d :: rest }
        | .customBangQuote k =>
            let fr := if env k then StackFrame.interpText else StackFrame.plainStr
            { st with frames := fr :: .interpHole d :: rest }
        | .dquote            => { st with frames := .plainStr :: .interpHole d :: rest }
        | .escapedDquote     => { st with frames := .plainStr :: .interpHole d :: rest }
        | .lbrace            => { st with frames := .interpHole (d + 1) :: rest }
        | .rbrace            =>
            match d with
            | 0     => { st with frames := .interpText :: rest }
            | d' + 1 => { st with frames := .interpHole d' :: rest }
        | _                  => st
    | [] =>
        match t with
        | .lineCommentStart  => { st with inLineComment := true }
        | .blockCommentOpen  => { st with blockDepth := 1 }
        | .builtinBangQuote  => { st with frames := [.interpText] }
        | .customBangQuote k =>
            let fr := if env k then StackFrame.interpText else StackFrame.plainStr
            { st with frames := [fr] }
        | .dquote            => { st with frames := [.plainStr] }
        | .escapedDquote     => { st with frames := [.plainStr] }
        | _                  => st

def runStackDangerMask (env : MacroEnv) : StackState → List StackTok → List Bool
  | _, [] => []
  | st, t :: ts =>
      let exposed := (t == .dangerPayload) && isStackCodeActive st
      exposed :: runStackDangerMask env (stepStack env st t) ts

def runStackUnterminated (env : MacroEnv) : StackState → List StackTok → Bool
  | st, [] => isStackUnclosedAtEof st
  | st, t :: ts => runStackUnterminated env (stepStack env st t) ts

def stackCustomIds : List StackTok → List Nat
  | [] => []
  | .customBangQuote k :: ts => k :: stackCustomIds ts
  | _ :: ts => stackCustomIds ts

def AllStackCustomIn (ts : List StackTok) (S : List Nat) : Prop :=
  ∀ k, StackTok.customBangQuote k ∈ ts → k ∈ S

theorem allStackCustomIn_stackCustomIds : ∀ (ts : List StackTok), AllStackCustomIn ts (stackCustomIds ts)
  | [] => fun _ h => nomatch h
  | t :: ts => by
      intro k hk
      simp only [List.mem_cons] at hk
      rcases hk with rfl | htail
      · simp [stackCustomIds]
      · cases t with
        | customBangQuote j =>
            simp only [stackCustomIds, List.mem_cons]
            exact Or.inr (allStackCustomIn_stackCustomIds ts k htail)
        | _ =>
            simp only [stackCustomIds]
            exact allStackCustomIn_stackCustomIds ts k htail

theorem stepStack_ext_on {e1 e2 : MacroEnv} {S : List Nat} (h : AgreesOn e1 e2 S)
    (st : StackState) (t : StackTok) (ht : ∀ k, t = .customBangQuote k → k ∈ S) :
    stepStack e1 st t = stepStack e2 st t := by
  unfold stepStack
  split
  · rfl
  · split
    · rfl
    · cases st.frames with
      | nil =>
          cases t <;> simp
          next k => rw [h k (ht k rfl)]
      | cons hd tl =>
          cases hd with
          | plainStr => cases t <;> rfl
          | interpText => cases t <;> rfl
          | interpHole d =>
              cases t <;> simp
              next k => rw [h k (ht k rfl)]

theorem runStackDangerMask_ext_on {e1 e2 : MacroEnv} {S : List Nat} (h : AgreesOn e1 e2 S) :
    ∀ (st : StackState) (ts : List StackTok), AllStackCustomIn ts S →
      runStackDangerMask e1 st ts = runStackDangerMask e2 st ts
  | _, [], _ => rfl
  | st, t :: ts, hts => by
      have ht : ∀ k, t = .customBangQuote k → k ∈ S := fun k hk =>
        hts k (hk ▸ List.mem_cons_self)
      have htail : AllStackCustomIn ts S := fun k hk => hts k (List.mem_cons_of_mem _ hk)
      simp only [runStackDangerMask, stepStack_ext_on h st t ht,
                 runStackDangerMask_ext_on h (stepStack e2 st t) ts htail]

theorem runStackUnterminated_ext_on {e1 e2 : MacroEnv} {S : List Nat} (h : AgreesOn e1 e2 S) :
    ∀ (st : StackState) (ts : List StackTok), AllStackCustomIn ts S →
      runStackUnterminated e1 st ts = runStackUnterminated e2 st ts
  | _, [], _ => rfl
  | st, t :: ts, hts => by
      have ht : ∀ k, t = .customBangQuote k → k ∈ S := fun k hk =>
        hts k (hk ▸ List.mem_cons_self)
      have htail : AllStackCustomIn ts S := fun k hk => hts k (List.mem_cons_of_mem _ hk)
      simp only [runStackUnterminated, stepStack_ext_on h st t ht,
                 runStackUnterminated_ext_on h (stepStack e2 st t) ts htail]

theorem runStackDangerMask_length (env : MacroEnv) :
    ∀ (st : StackState) (ts : List StackTok), (runStackDangerMask env st ts).length = ts.length
  | _, [] => rfl
  | st, t :: ts => by
      simp [runStackDangerMask, runStackDangerMask_length env (stepStack env st t) ts]

theorem runStackDangerMask_no_false_positive (env : MacroEnv) :
    ∀ (st : StackState) (ts : List StackTok), (.dangerPayload ∉ ts) → true ∉ runStackDangerMask env st ts
  | _, [], _ => by simp [runStackDangerMask]
  | st, t :: ts, hnot => by
      simp only [List.mem_cons, not_or] at hnot
      rcases hnot with ⟨hne, htail⟩
      have hhead : ((t == .dangerPayload) && isStackCodeActive st) = false := by
        cases hbeq : (t == .dangerPayload)
        · rfl
        · exfalso
          exact hne (eq_of_beq hbeq).symm
      have ih := runStackDangerMask_no_false_positive env (stepStack env st t) ts htail
      intro hmem
      simp only [runStackDangerMask, hhead, List.mem_cons] at hmem
      rcases hmem with htf | hrest
      · cases htf
      · exact ih hrest

def joinAllStackMasks (ts : List StackTok) : List MacroEnv → List Bool
  | [] => List.replicate ts.length false
  | e :: es => joinMasks (runStackDangerMask e initStackState ts) (joinAllStackMasks ts es)

def meetAllStackUnterminated (ts : List StackTok) : List MacroEnv → Bool
  | [] => true
  | e :: es => runStackUnterminated e initStackState ts && meetAllStackUnterminated ts es

theorem joinAllStackMasks_length (ts : List StackTok) :
    ∀ (envs : List MacroEnv), (joinAllStackMasks ts envs).length = ts.length
  | [] => by simp [joinAllStackMasks]
  | e :: es => by
      have h1 : (runStackDangerMask e initStackState ts).length = ts.length :=
        runStackDangerMask_length e initStackState ts
      have h2 : (joinAllStackMasks ts es).length = ts.length := joinAllStackMasks_length ts es
      simp only [joinAllStackMasks]
      rw [joinMasks_length _ _ (h1.trans h2.symm), h1]

theorem mem_true_joinAllStackMasks_of_mem (ts : List StackTok) :
    ∀ (envs : List MacroEnv) (e : MacroEnv),
      e ∈ envs → true ∈ runStackDangerMask e initStackState ts → true ∈ joinAllStackMasks ts envs
  | [], _, hmem, _ => nomatch hmem
  | e0 :: es, e, hmem, htrue => by
      have hlen : (runStackDangerMask e0 initStackState ts).length = (joinAllStackMasks ts es).length := by
        rw [runStackDangerMask_length, joinAllStackMasks_length]
      simp only [List.mem_cons] at hmem
      simp only [joinAllStackMasks]
      rcases hmem with rfl | htail
      · exact mem_true_joinMasks_left _ _ hlen htrue
      · exact mem_true_joinMasks_right _ _ hlen (mem_true_joinAllStackMasks_of_mem ts es e htail htrue)

theorem meetAllStackUnterminated_false_of_mem (ts : List StackTok) :
    ∀ (envs : List MacroEnv) (e : MacroEnv),
      e ∈ envs → runStackUnterminated e initStackState ts = false → meetAllStackUnterminated ts envs = false
  | [], _, hmem, _ => nomatch hmem
  | e0 :: es, e, hmem, hfalse => by
      simp only [List.mem_cons] at hmem
      simp only [meetAllStackUnterminated]
      rcases hmem with rfl | htail
      · simp [hfalse]
      · simp [meetAllStackUnterminated_false_of_mem ts es e htail hfalse]

theorem joinAllStackMasks_clean (ts : List StackTok) (hclean : .dangerPayload ∉ ts) :
    ∀ (envs : List MacroEnv), true ∉ joinAllStackMasks ts envs
  | [] => by simp [joinAllStackMasks]
  | e :: es =>
      joinMasks_all_false _ _
        (runStackDangerMask_no_false_positive e initStackState ts hclean)
        (joinAllStackMasks_clean ts hclean es)

/-- THEOREM 6A (Universal Pushdown Stack Power-Set Galois Join Soundness):
    For EVERY arbitrary heterogeneous `env : MacroEnv` and EVERY pushdown token stream `ts`
    (with arbitrary nesting of `{ ... }` braces, nested interpolated strings, `\\`, `\{`,
    and nested `/- ... -/` block comments), every active `dangerPayload` is exposed. -/
theorem pushdown_powerset_galois_join_sound
    (env : MacroEnv) (ts : List StackTok)
    (hdanger : true ∈ runStackDangerMask env initStackState ts) :
    true ∈ joinAllStackMasks ts (subsetEnvs (stackCustomIds ts)) := by
  rcases exists_agreeing_subsetEnv env (stackCustomIds ts) with ⟨e, he_mem, he_agree⟩
  have heq := runStackDangerMask_ext_on he_agree initStackState ts (allStackCustomIn_stackCustomIds ts)
  rw [heq] at hdanger
  exact mem_true_joinAllStackMasks_of_mem ts _ e he_mem hdanger

/-- THEOREM 6B (Universal Pushdown Zero False-Unterminated Meet). -/
theorem pushdown_powerset_meet_zero_false_unterminated
    (env : MacroEnv) (ts : List StackTok)
    (hvalid : runStackUnterminated env initStackState ts = false) :
    meetAllStackUnterminated ts (subsetEnvs (stackCustomIds ts)) = false := by
  rcases exists_agreeing_subsetEnv env (stackCustomIds ts) with ⟨e, he_mem, he_agree⟩
  have heq := runStackUnterminated_ext_on he_agree initStackState ts (allStackCustomIn_stackCustomIds ts)
  rw [heq] at hvalid
  exact meetAllStackUnterminated_false_of_mem ts _ e he_mem hvalid

/-- THEOREM 6C (Universal Pushdown Clean-Stream Non-Fabrication). -/
theorem pushdown_powerset_clean_stream_zero_false_positive
    (ts : List StackTok) (hclean : .dangerPayload ∉ ts) :
    true ∉ joinAllStackMasks ts (subsetEnvs (stackCustomIds ts)) :=
  joinAllStackMasks_clean ts hclean (subsetEnvs (stackCustomIds ts))

/-- Concrete kernel-reduced verification across all 4 live Lean 4.36.0 probes (a)-(d):
    (a) `bar! "\\" \n my_fmt!"\\{ <payload> }"` (`escapedBackslash` + real hole vs `escapedLbrace`),
    (b) nested `{ { a := 42 } + <payload> }` record braces inside a hole,
    (c) nested interpolated string `s!"outer:{ my_fmt!"inner:{ <payload> }" }"`,
    (d) nested block comment `my_fmt!"{ /- } \" -/ <payload> }"` inside a hole. -/
def probeAEscapedBackslash : List StackTok :=
  [ .customBangQuote 0, .escapedBackslash, .dquote, .newline
  , .customBangQuote 1, .escapedLbrace, .escapedBackslash, .lbrace, .dangerPayload, .rbrace, .dquote ]

def probeBNestedBraces : List StackTok :=
  [ .customBangQuote 1, .lbrace, .lbrace, .benignCode, .rbrace, .dangerPayload, .rbrace, .dquote ]

def probeCNestedInterp : List StackTok :=
  [ .builtinBangQuote, .lbrace, .customBangQuote 1, .lbrace, .dangerPayload, .rbrace, .dquote, .rbrace, .dquote ]

def probeDBlockCommentInHole : List StackTok :=
  [ .customBangQuote 1, .lbrace, .blockCommentOpen, .rbrace, .dquote, .blockCommentClose, .dangerPayload, .rbrace, .dquote ]

theorem pushdown_probes_abcd_verified :
    true ∈ joinAllStackMasks probeAEscapedBackslash (subsetEnvs (stackCustomIds probeAEscapedBackslash)) ∧
    meetAllStackUnterminated probeAEscapedBackslash (subsetEnvs (stackCustomIds probeAEscapedBackslash)) = false ∧
    true ∈ joinAllStackMasks probeBNestedBraces (subsetEnvs (stackCustomIds probeBNestedBraces)) ∧
    meetAllStackUnterminated probeBNestedBraces (subsetEnvs (stackCustomIds probeBNestedBraces)) = false ∧
    true ∈ joinAllStackMasks probeCNestedInterp (subsetEnvs (stackCustomIds probeCNestedInterp)) ∧
    meetAllStackUnterminated probeCNestedInterp (subsetEnvs (stackCustomIds probeCNestedInterp)) = false ∧
    true ∈ joinAllStackMasks probeDBlockCommentInHole (subsetEnvs (stackCustomIds probeDBlockCommentInHole)) ∧
    meetAllStackUnterminated probeDBlockCommentInHole (subsetEnvs (stackCustomIds probeDBlockCommentInHole)) = false := by
  decide

#print axioms pushdown_powerset_galois_join_sound
#print axioms pushdown_powerset_meet_zero_false_unterminated
#print axioms pushdown_powerset_clean_stream_zero_false_positive
#print axioms pushdown_probes_abcd_verified

#print axioms step_ext_on
#print axioms runDangerMask_ext_on
#print axioms runUnterminated_ext_on
#print axioms step_ext
#print axioms runDangerMask_ext
#print axioms runUnterminated_ext
#print axioms mem_true_joinMasks_left
#print axioms mem_true_joinMasks_right
#print axioms joinMasks_length
#print axioms runDangerMask_length
#print axioms dual_branch_meet_zero_false_unterminated
#print axioms runDangerMask_no_false_positive
#print axioms joinMasks_all_false
#print axioms dual_branch_clean_stream_zero_false_positive
#print axioms allCustomIn_customIds
#print axioms exists_agreeing_subsetEnv
#print axioms joinAllMasks_length
#print axioms mem_true_joinAllMasks_of_mem
#print axioms meetAllUnterminated_false_of_mem
#print axioms joinAllMasks_clean
#print axioms allStackCustomIn_stackCustomIds
#print axioms stepStack_ext_on
#print axioms runStackDangerMask_ext_on
#print axioms runStackUnterminated_ext_on
#print axioms runStackDangerMask_length
#print axioms runStackDangerMask_no_false_positive
#print axioms joinAllStackMasks_length
#print axioms mem_true_joinAllStackMasks_of_mem
#print axioms meetAllStackUnterminated_false_of_mem
#print axioms joinAllStackMasks_clean


/-- Filter candidate environments to terminated (lexically well-formed) branches (`unterminated = false`). -/
def validStackEnvs (ts : List StackTok) : List MacroEnv → List MacroEnv
  | [] => []
  | e :: es =>
      if runStackUnterminated e initStackState ts then
        validStackEnvs ts es
      else
        e :: validStackEnvs ts es

theorem mem_validStackEnvs (ts : List StackTok) :
    ∀ (envs : List MacroEnv) (e : MacroEnv),
      e ∈ envs → runStackUnterminated e initStackState ts = false → e ∈ validStackEnvs ts envs
  | [], _, hmem, _ => nomatch hmem
  | e0 :: es, e, hmem, hterm => by
      simp only [List.mem_cons] at hmem
      simp only [validStackEnvs]
      rcases hmem with rfl | htail
      · simp [hterm]
      · split
        · exact mem_validStackEnvs ts es e htail hterm
        · exact List.mem_cons_of_mem _ (mem_validStackEnvs ts es e htail hterm)

/-- THEOREM 7A (Valid-Branch Filtered Pushdown Power-Set Galois Join Soundness):
    For EVERY well-formed Lean 4 program (`runStackUnterminated env initStackState ts = false`)
    under ANY arbitrary heterogeneous `env`, restricting the Power-Set Galois Join strictly to
    terminated branches (`validStackEnvs`) remains 100% sound! -/
theorem pushdown_valid_filtered_powerset_galois_join_sound
    (env : MacroEnv) (ts : List StackTok)
    (hvalid : runStackUnterminated env initStackState ts = false)
    (hdanger : true ∈ runStackDangerMask env initStackState ts) :
    true ∈ joinAllStackMasks ts (validStackEnvs ts (subsetEnvs (stackCustomIds ts))) := by
  rcases exists_agreeing_subsetEnv env (stackCustomIds ts) with ⟨e, he_mem, he_agree⟩
  have heq_m := runStackDangerMask_ext_on he_agree initStackState ts (allStackCustomIn_stackCustomIds ts)
  have heq_u := runStackUnterminated_ext_on he_agree initStackState ts (allStackCustomIn_stackCustomIds ts)
  rw [heq_m] at hdanger
  rw [heq_u] at hvalid
  exact mem_true_joinAllStackMasks_of_mem ts _ e (mem_validStackEnvs ts _ e he_mem hvalid) hdanger

/-- Trial-32 Witness (`cb0! "{" \n -- "} \n ! "plain <danger_lookalike>".isEmpty`):
    Unfiltered join falsely exposes `<danger_lookalike>` inside a closed plain string because the
    unterminated `env 0 = true` branch inverts string polarity, whereas `validStackEnvs` eliminates
    the false alarm (`true ∉ joinAllStackMasks ...`) while keeping `runStackUnterminated = false`! -/
def trial32PolarityWitness : List StackTok :=
  [ .customBangQuote 0, .lbrace, .dquote, .newline
  , .lineCommentStart, .dquote, .rbrace, .newline
  , .dquote, .dangerPayload, .dquote, .benignCode ]

theorem trial32_valid_filter_eliminates_polarity_false_positive :
    runStackUnterminated noMacroEnv initStackState trial32PolarityWitness = false ∧
    true ∉ runStackDangerMask noMacroEnv initStackState trial32PolarityWitness ∧
    true ∈ joinAllStackMasks trial32PolarityWitness (subsetEnvs (stackCustomIds trial32PolarityWitness)) ∧
    true ∉ joinAllStackMasks trial32PolarityWitness
      (validStackEnvs trial32PolarityWitness (subsetEnvs (stackCustomIds trial32PolarityWitness))) := by
  decide

#print axioms mem_validStackEnvs
#print axioms pushdown_valid_filtered_powerset_galois_join_sound
#print axioms trial32_valid_filter_eliminates_polarity_false_positive

end U202QuoteEclipseAutomata
