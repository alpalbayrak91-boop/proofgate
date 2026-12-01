-- SPDX-License-Identifier: MIT
set_option autoImplicit false
set_option warningAsError true

namespace ProofGateAstFfSurfaceMonotonicity

/-- Monotonic surface preservation from `base` to `head` modulo an explicit
    authorized deprecation predicate `deprecated`. -/
def MonotonePreserved {Sym : Type} (base head deprecated : Sym → Prop) : Prop :=
  ∀ x : Sym, base x → head x ∨ deprecated x

/-- Strict surface preservation with zero authorized deprecations. -/
def StrictPreserved {Sym : Type} (base head : Sym → Prop) : Prop :=
  ∀ x : Sym, base x → head x

/-- Theorem 1 (Universal Reflexivity): Any surface preserves itself under any
    deprecation policy. -/
theorem thm01_monotone_refl {Sym : Type} (s deprecated : Sym → Prop) :
    MonotonePreserved s s deprecated := by
  intro x hx
  exact Or.inl hx

/-- Theorem 2 (Universal Fast-Forward Chain Transitivity): If `s0 → s1` is
    monotone modulo `dep01` and `s1 → s2` is monotone modulo `dep12`, then
    `s0 → s2` is monotone modulo the union `dep01 ∪ dep12`. -/
theorem thm02_monotone_trans {Sym : Type}
    (s0 s1 s2 dep01 dep12 : Sym → Prop)
    (h01 : MonotonePreserved s0 s1 dep01)
    (h12 : MonotonePreserved s1 s2 dep12) :
    MonotonePreserved s0 s2 (fun x => dep01 x ∨ dep12 x) := by
  intro x hx0
  cases h01 x hx0 with
  | inl hx1 =>
    cases h12 x hx1 with
    | inl hx2 => exact Or.inl hx2
    | inr hd12 => exact Or.inr (Or.inr hd12)
  | inr hd01 =>
    exact Or.inr (Or.inl hd01)

/-- Theorem 3 (Strict Zero-Deprecation Preorder Transitivity): Without
    deprecations, fast-forward surface preservation is closed under arbitrary
    two-step composition `s0 → s1 → s2`. -/
theorem thm03_strict_trans {Sym : Type}
    (s0 s1 s2 : Sym → Prop)
    (h01 : StrictPreserved s0 s1)
    (h12 : StrictPreserved s1 s2) :
    StrictPreserved s0 s2 := by
  intro x hx0
  exact h12 x (h01 x hx0)

/-- Added-lines-only patch gate (models legacy v1.0 auto-publish,
    which inspects only `+` lines and ignores `-` deletions). -/
def AddedLinesOnlyAdmissible (hasSecret hasDollar hasSorryOnAdded : Bool) : Prop :=
  hasSecret = false ∧ hasDollar = false ∧ hasSorryOnAdded = false

/-- Full AST fast-forward and auto-publish admissibility predicate combining
    added-line hygiene, CLI/Action surface monotonicity, test & internal module
    import resolution, root-layout hygiene, and regex control-byte integrity. -/
structure FullFfGateAdmissible {Sym Mod : Type}
    (hasSecret hasDollar hasSorryOnAdded hasCtrlByteRegex : Bool)
    (cliBase cliHead cliDep : Sym → Prop)
    (actBase actHead actDep : Sym → Prop)
    (testImports repoModules : Mod → Prop) : Prop where
  addedClean : AddedLinesOnlyAdmissible hasSecret hasDollar hasSorryOnAdded
  noCtrlByteRegex : hasCtrlByteRegex = false
  cliMonotone : MonotonePreserved cliBase cliHead cliDep
  actMonotone : MonotonePreserved actBase actHead actDep
  importsResolve : StrictPreserved testImports repoModules

/-- Theorem 4 (Separation Against Added-Lines-Only Auto-Publish Blindness):
    For any symbol `w` present in `actBase`, absent in `actHead`, and not in
    `actDep`, an added-lines-only gate accepts clean `+` patches while
    `FullFfGateAdmissible` strictly rejects the merge. -/
theorem thm04_added_only_blind_on_surface_deletion {Sym Mod : Type}
    (cliBase cliHead cliDep : Sym → Prop)
    (actBase actHead actDep : Sym → Prop)
    (mImports mRepos : Mod → Prop)
    (w : Sym)
    (hwBase : actBase w)
    (hwDrop : ¬ actHead w)
    (hwNotDep : ¬ actDep w) :
    AddedLinesOnlyAdmissible false false false ∧
      ¬ FullFfGateAdmissible false false false false
          cliBase cliHead cliDep actBase actHead actDep mImports mRepos := by
  refine ⟨⟨rfl, rfl, rfl⟩, ?_⟩
  intro hFull
  cases hFull.actMonotone w hwBase with
  | inl hInHead => exact hwDrop hInHead
  | inr hInDep => exact hwNotDep hInDep

/-- Theorem 5 (Separation Against Missing Companion Module Imports):
    If any test imports a module `m` absent from `repoModules`,
    `FullFfGateAdmissible` strictly rejects even when CLI and Action surfaces
    are preserved. -/
theorem thm05_missing_companion_import_rejected {Sym Mod : Type}
    (hasSecret hasDollar hasSorryOnAdded hasCtrlByteRegex : Bool)
    (cliBase cliHead cliDep : Sym → Prop)
    (actBase actHead actDep : Sym → Prop)
    (testImports repoModules : Mod → Prop)
    (m : Mod)
    (hmImp : testImports m)
    (hmMissing : ¬ repoModules m) :
    ¬ FullFfGateAdmissible hasSecret hasDollar hasSorryOnAdded hasCtrlByteRegex
        cliBase cliHead cliDep actBase actHead actDep testImports repoModules := by
  intro hFull
  exact hmMissing (hFull.importsResolve m hmImp)

/-- Theorem 6 (Control-Byte Regex Corruption Guard):
    Models ASCII 0x08 backspace corruption in regex literals:
    whenever `hasCtrlByteRegex = true`, `FullFfGateAdmissible` rejects. -/
theorem thm06_ctrl_byte_regex_corruption_rejected {Sym Mod : Type}
    (hasSecret hasDollar hasSorryOnAdded : Bool)
    (cliBase cliHead cliDep : Sym → Prop)
    (actBase actHead actDep : Sym → Prop)
    (testImports repoModules : Mod → Prop) :
    ¬ FullFfGateAdmissible hasSecret hasDollar hasSorryOnAdded true
        cliBase cliHead cliDep actBase actHead actDep testImports repoModules := by
  intro hFull
  exact Bool.noConfusion hFull.noCtrlByteRegex

/-- Unittest discovery safety check for `tests/test_*.py` modules on stdlib
    runners without pytest installed. -/
def unittestDiscoverSafe (hasTopLevelTestDef hasTestCaseSubclass hasUncondPytestImport : Bool) : Bool :=
  (!hasUncondPytestImport) && ((!hasTopLevelTestDef) || hasTestCaseSubclass)

/-- Theorem 7 (Universal Soundness and Completeness of Unittest Discovery Gate):
    `unittestDiscoverSafe` returns `true` iff there is no unconditional top-level
    `import pytest` and every module with top-level `def test_*` functions also
    exposes a `unittest.TestCase` subclass. -/
theorem thm07_unittest_discover_safe_iff
    (hasTop hasSub hasPytest : Bool) :
    unittestDiscoverSafe hasTop hasSub hasPytest = true ↔
      (hasPytest = false ∧ (hasTop = true → hasSub = true)) := by
  cases hasTop <;> cases hasSub <;> cases hasPytest
  · exact ⟨fun _ => ⟨rfl, fun h => Bool.noConfusion h⟩, fun _ => rfl⟩
  · exact ⟨fun h => Bool.noConfusion h, fun ⟨hp, _⟩ => Bool.noConfusion hp⟩
  · exact ⟨fun _ => ⟨rfl, fun h => Bool.noConfusion h⟩, fun _ => rfl⟩
  · exact ⟨fun h => Bool.noConfusion h, fun ⟨hp, _⟩ => Bool.noConfusion hp⟩
  · exact ⟨fun h => Bool.noConfusion h, fun ⟨_, hts⟩ => hts rfl⟩
  · exact ⟨fun h => Bool.noConfusion h, fun ⟨hp, _⟩ => Bool.noConfusion hp⟩
  · exact ⟨fun _ => ⟨rfl, fun _ => rfl⟩, fun _ => rfl⟩
  · exact ⟨fun h => Bool.noConfusion h, fun ⟨hp, _⟩ => Bool.noConfusion hp⟩

/-- Theorem 8 (Universal 2x2 Gram Frobenius Vendi Separation):
    For any positive fixed-point scale `s > 0`, the squared Frobenius norm of an
    orthogonal 2-handler Gram matrix `[[s, 0], [0, s]]` (`2 * (s * s)`) is
    strictly smaller than that of a cloned 2-handler Gram matrix `[[s, s], [s, s]]`
    (`4 * (s * s)`), establishing strict reciprocal order-2 Vendi dominance
    for all `s > 0`. -/
theorem thm08_gram_frobenius_orthogonal_strict_lt_clone
    (s : Nat) (hs : 0 < s) :
    2 * (s * s) < 4 * (s * s) := by
  have hsq : 0 < s * s := Nat.mul_pos hs hs
  have h24 : 2 < 4 := Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))
  exact Nat.mul_lt_mul_of_pos_right h24 hsq

/-- Concrete finite witness encoding the historical EYLEM-623 transition:
    `0 = ALLOWED_ACTION_MODES`, `1 = _parse_strict_bool`, `2 = --audit-workflows`,
    `3 = --ast-v3`. -/
def baseSurfaceEylem623 (k : Nat) : Bool := k == 0 || k == 1 || k == 2 || k == 3
def brokenMainA9b49cb (k : Nat) : Bool := k == 3
def healedMain57df26a (k : Nat) : Bool := k == 0 || k == 1 || k == 2 || k == 3

def boolSubset4 (f g : Nat → Bool) : Bool :=
  (!f 0 || g 0) && (!f 1 || g 1) && (!f 2 || g 2) && (!f 3 || g 3)

/-- Theorem 9 (Finite Concrete EYLEM-623 Replay Witness via `rfl`):
    Confirms `boolSubset4 baseSurfaceEylem623 brokenMainA9b49cb = false` while
    `boolSubset4 baseSurfaceEylem623 healedMain57df26a = true`. -/
theorem thm09_eylem623_concrete_replay_witness :
    boolSubset4 baseSurfaceEylem623 brokenMainA9b49cb = false ∧
      boolSubset4 baseSurfaceEylem623 healedMain57df26a = true := by
  exact ⟨rfl, rfl⟩

/-- Transitive internal package dependency closure: every test import is in
    `repoModules`, and every internal edge `m1 → m2` from an existing module
    lands in `repoModules`. -/
structure TransitiveImportClosed {Mod : Type}
    (testImports repoModules : Mod → Prop)
    (internalDeps : Mod → Mod → Prop) : Prop where
  directClosed : StrictPreserved testImports repoModules
  stepClosed : ∀ m1 m2 : Mod, repoModules m1 → internalDeps m1 m2 → repoModules m2

/-- Theorem 10 (2-Hop Missing Internal Companion Rejection — PG-FFSM-G1):
    Models the live `f571806` failure where `test_bridge` imports `bridge`
    (`repoModules m1` holds), `bridge` imports `companion` (`internalDeps m1 m2`),
    and `companion` is absent from `repoModules` (`¬ repoModules m2`).
    Direct test-only import checks accept, whereas `TransitiveImportClosed` rejects. -/
theorem thm10_two_hop_missing_internal_companion_rejected {Mod : Type}
    (testImports repoModules : Mod → Prop)
    (internalDeps : Mod → Mod → Prop)
    (m1 m2 : Mod)
    (hTest : testImports m1)
    (hM1 : repoModules m1)
    (hEdge : internalDeps m1 m2)
    (hMissingM2 : ¬ repoModules m2) :
    (testImports m1 ∧ repoModules m1) ∧
      ¬ TransitiveImportClosed testImports repoModules internalDeps := by
  refine ⟨⟨hTest, hM1⟩, ?_⟩
  intro hClosed
  exact hMissingM2 (hClosed.stepClosed m1 m2 hM1 hEdge)

/-- Package root layout discipline: every root-level `.py` file must belong to
    `allowedRootPy` (prevents `_strip_repo_prefix` stray root module drops). -/
def RootLayoutClean {Path : Type} (rootPyFiles allowedRootPy : Path → Prop) : Prop :=
  StrictPreserved rootPyFiles allowedRootPy

/-- Theorem 11 (Root-Stray Module Rejection — PG-FFSM-G2):
    Models `d7c0952` where a module dropped at repository root (`rootPyFiles p`)
    outside `allowedRootPy` is strictly rejected by `RootLayoutClean`. -/
theorem thm11_root_stray_py_rejected {Path : Type}
    (rootPyFiles allowedRootPy : Path → Prop)
    (p : Path)
    (hRoot : rootPyFiles p)
    (hNotAllowed : ¬ allowedRootPy p) :
    ¬ RootLayoutClean rootPyFiles allowedRootPy := by
  intro hClean
  exact hNotAllowed (hClean p hRoot)

/-- Pre-merge gate evaluation pinned to the trusted `base` revision's gate
    predicate rather than the untrusted `candidate` branch's gate predicate. -/
def TrustedBaseGateAccepts {Rev : Type}
    (gateAt : Rev → Rev → Rev → Prop)
    (base candidate : Rev) : Prop :=
  gateAt base base candidate

def UntrustedCandidateGateAccepts {Rev : Type}
    (gateAt : Rev → Rev → Rev → Prop)
    (base candidate : Rev) : Prop :=
  gateAt candidate base candidate

/-- Theorem 12 (Self-Weakening Gate Bypass Resistance — PG-FFSM-G3):
    Even if an untrusted `candidate` branch rewrites its own copy of the gate
    so `gateAt candidate base candidate` holds (`UntrustedCandidateGateAccepts`),
    evaluating under the trusted `base` gate (`TrustedBaseGateAccepts`)
    still strictly rejects whenever `¬ gateAt base base candidate`. -/
theorem thm12_trusted_base_gate_blocks_self_weakening {Rev : Type}
    (gateAt : Rev → Rev → Rev → Prop)
    (base candidate : Rev)
    (hBaseRejects : ¬ gateAt base base candidate)
    (hCandSelfAccepts : gateAt candidate base candidate) :
    UntrustedCandidateGateAccepts gateAt base candidate ∧
      ¬ TrustedBaseGateAccepts gateAt base candidate := by
  exact ⟨hCandSelfAccepts, hBaseRejects⟩

#print axioms thm01_monotone_refl
#print axioms thm02_monotone_trans
#print axioms thm03_strict_trans
#print axioms thm04_added_only_blind_on_surface_deletion
#print axioms thm05_missing_companion_import_rejected
#print axioms thm06_ctrl_byte_regex_corruption_rejected
#print axioms thm07_unittest_discover_safe_iff
#print axioms thm08_gram_frobenius_orthogonal_strict_lt_clone
#print axioms thm09_eylem623_concrete_replay_witness
#print axioms thm10_two_hop_missing_internal_companion_rejected
#print axioms thm11_root_stray_py_rejected
#print axioms thm12_trusted_base_gate_blocks_self_weakening

end ProofGateAstFfSurfaceMonotonicity
