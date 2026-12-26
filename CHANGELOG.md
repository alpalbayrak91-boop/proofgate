# Changelog

All notable changes to ProofGate are documented in this file.

## [2.14.5] - 2026-12-26

### Added & Fixed
- **Post-merge `PG-G30-JUNK-DIVZERO` scope/polarity isolation & `--trust=0` receipt target binding (PR #210):** Hardened scoped local guard tracking (`_g30_local_guard_kinds`, binder shadowing, `Int.toNat` strict positivity) against implication-polarity and rebinding leaks; blocked non-kernel, early-exit, `--stdin`, spaced `-D`, and post-`--` CLI flags in `audit_lean_cli_flags` and `_validate_trust0_lean_cmd`; bound kernel receipts to resolved target paths/CWD (`expected_lean_path`, `cmd_cwd`), `static_gate_passed`, and verified `#print axioms` compiler output across `check-lean` and `check-lean-v3`.
- **Static prescan guillemet/interpolated-bang lexer, `prio` evaluator & `.olean` protocol hardening (PR #200, PR #211, PR #213):** Closed guillemet (`«...»`), Char-literal quote, and custom/bare bang (`s!`, `m!`, `k!`, `!`) interpolated-string comment/raw-string lexer eclipses; added Lean 4 `prio` arithmetic & `default_instance` evaluation plus `unif_hint`, `binder_predicate`, `simproc`, and `debug.skipKernelTC` prescan rules; hardened `strict_olean_policy` against >4300-digit count DoS, non-LF/tab/NBSP protocol framing, and empty module frames (`require_audited_modules=True`).
- **Orbit exhaustion & zero-binary `check-lrat` CLI/SARIF hardening (PR #204, PR #207, PR #208, PR #212):** Added `proofgate check-lrat` zero-binary stdlib LRAT verifier with hardened SARIF v2.1.0 artifact URIs (`normalize_sarif_artifact_uri_v2`) and C4 quickstart, rejected undefined/unallocated deletion clause IDs (`LRAT_DELETE_UNDEFINED_CLAUSE_ID`), enforced fail-closed orbit/LRAT completeness & schema policies (`ATK-27A..D`, 320-cell policy matrix), and added the Pure-Init Lean 4 `OrbitExhaustionSoundness.lean` proof (`E643` sidecar).

## [2.14.4] - 2026-12-25

### Added & Fixed
- **Lean 4 `PG-G30-JUNK-DIVZERO` guarded-division calibration (PR #205):** Eliminated false positives when local positivity/non-zero guards (`1 <= q`, `0 < q`, `q != 0`, `q.den`) are present, while preserving fail-closed rejection of unguarded division and forbidden `set_option linter.*` overrides (`PG_SETOPT_FORBIDDEN_PREFIX`).
- **`check-parity-v8 --public-only` opt-in flag (PR #205):** Added backward-compatible `--public-only` (`public_only=False` default) so modules with `private lemma` / `private theorem` helpers can be audited against expected public theorem counts without false mismatches while preserving custom/unused private axiom detection.
- **Lean 4 `--trust=0` receipt adapter & `check-lean --compile --receipt-out` (PR #205):** Added `build_lean_trust0_receipt()` / `write_lean_trust0_receipt()` and `--compile --receipt-out <path>` (fail-closed `REJECT_RECEIPT_REQUIRES_COMPILE` without `--compile`) binding real `lean --trust=0` compilation output and source SHA-256 into ProofGate's Ed25519 signed receipt workflow.
- **Release distribution trio regression contract (PR #203):** Enforced wheel + sdist + `SHA256SUMS.txt` distribution trio validation in `tests/test_release_dist_trio_contract.py`.

## [2.14.3] - 2026-12-25

### Fixed
- **OASIS SARIF 2.1.0 schema compliance across CLI, API, and `precheck_v2` (PR #197, PR #198, PR #199, PR #201):** Unified `export_sarif(..., kural3_zero_chr36=True)`, CLI `_emit_gate_output`, and `precheck_v2.to_sarif_210_v2(..., kural3_zero_chr36=True)` so `--kural3-zero-chr36` omits the optional `chr(36)+"schema"` root key (instead of emitting non-standard `sarif_schema_uri`), strips `chr(36)` recursively, and validates with 0 errors against official OASIS `sarif-2.1.0.json`; `verify_sarif_roundtrip` now rejects injected `sarif_schema_uri` (`KURAL3_FORBIDDEN_SARIF_SCHEMA_URI`).
- **Fail-closed `proofgate-mcp` missing optional dependency handling & `PG-LEAN-013` dedup (PR #197):** `proofgate-mcp` exits cleanly with `RC=2` and a single-line actionable install hint when `[mcp]` extras are absent, and single-line `@[implemented_by]` findings emit once without duplication.
- **Pre-proof v2 bundle verification docs & regression coverage (PR #201):** Documented `proofgate check-preproof --verify-bundle` (valid `RC=0`/`RC=1`, tampered fail-closed `RC=2` without writing SARIF, and v1 `--demo` `BAD_SCHEMA_VERSION` note) in `README.md` and added `tests/test_precheck_v2_verify_bundle_cli.py`.

## [2.14.2] - 2026-12-25

### Fixed
- **Non-Lake `.git` repository root discovery in transitive Lean import scanner (`proofgate/lean_import_scanner.py`):** `discover_project_root` now falls back to the nearest `.git` ancestor when no Lake markers (`lakefile.toml`, `lakefile.lean`, `lean-toolchain`) exist (preserving Lake marker priority for nested packages), and `scan_lean_transitive_imports` also includes the entry file's relative parent directory in `src_dirs` so both repo-root-relative (`import formal.Helper`) and sibling-relative (`import Helper`) local imports resolve inside `project_root` with repo-relative SARIF v2.1.0 URIs.
- **Regression coverage (`tests/test_lean_transitive_imports.py`):** Added tests for 2-hop transitive `macro` rejection and SARIF v2.1.0 `ruleId`/`uri`/`startLine` reporting in non-Lake `.git` repositories, sibling-relative imports, and nested Lake project root priority.

## [2.14.1] - 2026-12-25

### Fixed
- **`strict=True` + `no_print_axioms=True` separation (`proofgate/lean_gate.py`, `proofgate/lean_v3_hardened_gate.py`):** Passing `require_print_axioms=False` (`--no-print-axioms` / Action `no_print_axioms: "true"`) under `strict=True` now exempts only `#print axioms` gates (`PG-LEAN-008`) while keeping `require_auto_implicit_false`, vacuity checks, and `macro`/metaprogramming rejection (`REJECT_METAPROG_KERNEL_EXPANSION`) fully enforced.
- **GitHub Actions defaults & docs (`README.md`):** Removed the temporary `strict: "false"` workaround from the Lean-free GitHub Actions snippet and aligned all release version parity sources to `2.14.1`.
- **Regression coverage (`tests/test_strict_no_print_axioms.py`):** Added positive and negative tests across `check_lean_source`, `check_lean_source_v3`, CLI `--strict --no-print-axioms`, `ActionRunner`, and transitive helper imports.

## [2.14.0] - 2026-12-25

### Added
- **Fail-Closed Transitive Local `import` Scanner (`proofgate check-lean --scan-imports`, PR #184):** Closes the single-file blind spot documented in `docs/LEAN_437_BENCHMARK.md` by walking local workspace `.lean` imports (`--project-root`, `--max-import-depth`, `--max-import-files`, `--require-all-imports-resolved`) with comment/string-aware Lean 4.37+ header parsing (`module`, `prelude`, `public`/`private`/`meta` `import [all]`), symlink/traversal confinement (`O_NOFOLLOW` + `S_ISREG` + 10 MiB cap), cycle tracking, `PG-LEAN-016..018` SARIF rule catalog entries, and multi-file SARIF v2.1.0 / JUnit XML locations.
- **4-Way `ProofGate` Disambiguation & Prior Art (`README.md`, PR #184):** Clearly distinguishes `alpalbayrak91-boop/proofgate` from Yang et al. (ICML 2026 AI4Math Workshop, OpenReview `uMTF54muYL` / `edisonly1/proofgate`), PyPI `proofgate` (`proofgate.xyz`), and PyPI `proofgate-runtime` (`gamAI`).

## [2.13.2] - 2026-12-25

- **Lean 4.37+ boundary & benchmark (PR #179):** Added `docs/LEAN_437_BENCHMARK.md` (13 live scenarios against `leanprover/lean4:v4.37.0-rc1` `lake check --paranoid` & `lake comparator --paranoid` with `bwrap`), deprecated `check-kernel` and `diff-lean` for Lean 4.37+, and explicitly narrowed `check-lean` to a single-file source-policy pre-screen (T06–T09: `@[implemented_by]`, `@[extern]`, `set_option`, vacuous hypotheses; no transitive import scanning).
- **Repo-wide SARIF URI injection & traversal hardening (PR #180, PR #181, PR #183):** Closed URI injection and percent-encoded traversal across all 12 `*sarif*.py` exporters, stripped `_parent_` segments in `sanitize_sarif_uri_v271`, hardened 50 additional `artifactLocation.uri` writers across `proofgate/` and `vitrin/` (76 AST writers audited) via `normalize_sarif_artifact_uri_v2`, and added a permanent repo-wide AST CI guardrail (`tests/test_sarif_uri_injection_all_12_exporters.py`).
- **README release parity & pinned install (PR #178):** Aligned top-level README version strings, added pinned tag install instructions, and enforced README version parity in `scripts/verify_release_version_parity.py`.

## [2.13.1] - 2026-12-24

### Fixed
- **`check-olean-policy --root` outside-root path handling (PR #176):** Passing a target path outside `--root` now fails closed with structured `REJECT_OLEAN_TARGET_OUTSIDE_ROOT` (`RC=1`) across JSON, SARIF, and JUnit instead of raising an unhandled `ValueError` traceback.
- **`check-olean-policy` SARIF rule catalog (PR #176):** Registered `PG-OLEAN-001` (`REJECT_TOTAL_TIMEOUT_EXCEEDED`), `PG-OLEAN-002` (`REJECT_INVALID_TIMEOUT_BUDGET`), and `PG-OLEAN-003` (`REJECT_OLEAN_TARGET_OUTSIDE_ROOT`) in `_RULE_CATALOG` instead of falling back to generic `PG-LEAN-999`.
- **Fail-closed file and JSON reads across 10 CLI subcommands (PR #176):** `check-g61-dbm`, `check-spec-bridge`, `check-pg34-ci-v2`, `check-clique-unroll`, `check-g46-guardaware`, `check-parity-v8`, `check-compass-g31`, `check-g78-v2`, `rse-pin`, and `check-circularity` emit structured fail-closed errors without raw Python tracebacks on missing, directory, non-UTF-8, or malformed JSON inputs.
- **Clean UNIX pipe handling (PR #176):** Suppresses raw `BrokenPipeError` tracebacks when piping CLI output to short-reading consumers such as `head`.
- **README Layer 5 version parity (PR #176, updated for v2.13.1):** Aligned Layer 5 reference link to the current release.

## [2.10.1] - 2026-12-24

### Added
- **CLI `-V` / `--version` Flag (PR #157):** Adds standard top-level `proofgate --version` / `-V` reporting `proofgate 2.10.1` dynamically from `proofgate.__version__`.

### Fixed
- **Honest Static Evidence Labels Across `check-lean-v3` & `check_lean_source()` (PR #156):** Aligns `check-lean-v3` and library `check_lean_source()` static-only passes with `STATIC_ACCEPT_NOT_COMPILED` / `evidence_level: "STATIC_ONLY"` and uses dynamic CLI version in parser description.
- **First-Run UX, Dynamic `--self-test` Version & `check-kernel` Warning (PR #157):** Fixes hardcoded `"2.1.0"` in `--self-test`, emits an actionable `stderr` warning when `check-kernel --receipt-out` writes a `SKIPPED_NO_TOOLCHAIN` receipt without Lean 4, updates `README.md` quickstarts with copy-pasteable `Proof.lean`, `--require-toolchain`, and `oeis_local.json` setup, and fixes `tests/test_docs_and_hygiene.py` to match `docs/index.html` dynamically against `proofgate.__version__`.
- **GitHub Pages Version Alignment (`312f9c7`):** Updates `docs/index.html` version headers to match the current release.

## [2.10.0] - 2026-12-23

### Added
- **Unified `check-preproof` + OEIS Snapshot Gate & Signed Receipt Hardening (PR #153):** Adds the 3-state `check-preproof` counterexample and local OEIS JSON snapshot verification gate (SARIF `PG-PRE-000..002`), domain-agnostic `load_and_verify_signed_receipt` envelope hardening, and optional float-free `canon_version=2` domain separation.

### Fixed
- **Honest `check-lean` Static Evidence Labeling (PR #152):** `proofgate check-lean` no longer reports `QED_ACCEPT` when Lean was never executed; static-only passes now report `primary_code: "STATIC_ACCEPT_NOT_COMPILED"`, `evidence_level: "STATIC_ONLY"`, `kernel_checked: false`, and emit a stderr warning (`::warning` in GitHub Actions). `QED_ACCEPT` is reserved for verified `--compile` or `--receipt` runs. Note: `check-lean-v3` and library `check_lean_source()` static `QED_ACCEPT` behavior remain unchanged in this release.
- **Safe Git-URL Install Documentation (PR #151):** Replaces unsourced PyPI install commands across docs with explicit `git+https://github.com/alpalbayrak91-boop/proofgate` install instructions and adds a regression guard (`tests/test_install_instructions.py`), noting that PyPI `proofgate` (`0.1.1`) belongs to an unrelated project.
- **NDJSON Parser & Action Runner Hardening (PR #145):** Hardens `expr-dag-meta` NDJSON parsing, single-parse CLI handling, and Action Runner pair/SARIF wiring.

## [2.1.0] - 2026-11-29

### Added
- **Omni-Gate v2.1.0 Multi-Pipeline Stable FDR (`sFDR`) & Bose-Bartroff Certified E-Value Auditor** (`proofgate/v210_sfdr_bose_bartroff_omnigate_auditor.py`, CLI `proofgate check-sfdr-v210`, Action `INPUT_MODE=check-sfdr-v210`): implements inverse-count normalized continuous multi-pipeline allocations with abstention reserve mass (`sFDR <= alpha`, closing `PG-SFDR-D1` naive-frequency inflation and `PG-SFDR-D2` empty-run active-only inflation per Ramdas, arXiv:2611.19585v1) and exact optimal conditional e-value inclusion probabilities `pi_i*(x) = min(1, (alpha/K) * sum_j min(x_i, x_j))` dominating standard `e-BH` (Bose & Bartroff, arXiv:2611.01333v1), plus `ProofGateV210SfdrBoseBartroffOmniGateSoundness.lean` (24/24 Pure-Init Lean 4.36.0 `--trust=0 -DwarningAsError=true` theorems, C++ `leanchecker` verified).
- **CloakFEM AST v3.2.0 Full Unification (`a385885` + `4c86c2b`)**: combines `D11..D16` static/dynamic format-width bombs, `expandtabs`, 2-arg `iter(callable, sentinel)`, `math.factorial`/`comb`/`perm`, default-argument/container/subscript/comprehension builtin aliasing, PEP 634 `ast.Match` guard/pattern/capture propagation, sequence-variable length tracking, intra-scope recursion amplification (`PG-AST-018`), `itertools` combinatorial explosion (`PG-AST-019`), and `GapScore` + `VAS_1`/`VAS_2` + `Closed e-BH` portfolio gating (`--showcase-v32`, `ProofGateAstV32CloudRunGapVendiSoundness.lean` 23/23 declarations).
- **RepoReuse AST v2.3.0 Hardened (`16f9e72`)**: `PG-REPOR-001..004` wheel-reinvention gate, `D1..D13` dead-branch/local-receiver/dotted-alias/lambda/async closures, `iai_refactor_clone_to_delegation` AST rewriter, `qVS_1`/`qVS_2` Quality-Weighted Vendi gating (arXiv:2405.02449v1), multi-file UTF-16 SARIF v2.1.0 `source_by_uri` exporter, and `ProofGateRepoReuseCliSarifV23Soundness.lean` (24/24 theorems).
- **Gate G77 v2.0.0 Hardened & HRD v2.1.1 (`cc55b3b` / `1b70ba1`)**: Lean 4 SemantEq proof-term auditor, Entailment-Graph frontier residue, AuXSpec truth-table agreement, CreativeDC + IaI `qVS_2` showcase (`proofgate check-g77 --v2`), Inventa-JevRSI-AutoQS Harness RPC Durable `check-harness-rpc-durable`, and 78 Pure-Init Lean 4.36.0 theorems across 4 formal modules.
- **PG-34 CI v2 & v4 Paranoid `.olean` Replay (`ee95935`)**: certified `.olean` SHA-256 cache key, `StatementPin.lean`, TOCTOU digest verification, C++ `leanchecker` replay, and PEP 562 lazy CLI re-export compatible with `python -W error -m proofgate.cli`.

## [2.0.0] - 2026-11-26

### Added
- Initial 6-layer Omni-Gate suite (Lean 4 faithfulness/vacuity/substance/diff/kernel-replay, Trajectory DIFC + HMAC-SHA256 Macaroons, CloakFEM AST, RFC 6962/8785 Merkle receipts, SLSA v1.0 DSSEv1, SARIF v2.1.0).

- **RepoReuse v2.3.2 D14a..D14d Residual Closure (`NK-K4-REPOR-V23-MODCALL-ARITH-EMPTYPR-LOCALIMP-20261129`):** Removed wildcard `modcall:` spoofing (`D14a`), added bounded `UnaryOp`/`BinOp` constant folding (`D14b`), fixed empty-PR integer `10000` bps (`D14c`), resolved function-local `from ... import ... as` aliases (`D14d`), and added `formal/ProofGateRepoReuseD8D14DifferentialSoundness.lean` (`11` Lean 4.36.0 theorems).
