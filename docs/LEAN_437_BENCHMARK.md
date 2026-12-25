# ProofGate v2.13.1 vs. Official Lean 4.37 (`lake check --paranoid` & `lake comparator --paranoid`)

Live benchmark conducted on **2026-12-24 / 2026-12-25** against `leanprover/lean4:v4.37.0-rc1` (commit `0b77e12952ad39077d80d8bd6b66d601f225c321`) and ProofGate `v2.13.1` (`8d9de878`), reconciled with the **2026-12-22** `v4.37.1` (`6be762c4`) + `bwrap` benchmark.

## Part 1: 8-Case Kernel Soundness & Mathlib Benchmark (`sinama`)

| Case | Expected | `check-lean` (default) | `check-lean --no-print-axioms` | `check-lean --strict --compile` | `check-kernel --require-toolchain` | Official `lake check --paranoid` (6 kernels) |
|---|---|---|---|---|---|---|
| `acik17305` (`run_meta`/`setEnv` `0 = 1`) | REJECT | REJECT (`REJECT_MISSING_PRINT_AXIOMS`, 0.23s) | **ACCEPT (FN)** (0.18s) | REJECT (`setEnv`, 1.80s) | REJECT (`lean_rc=-6`, 0.69s) | **failure** (6/6 kernels `failure`, 0.31s check) |
| `aksiyom` (custom `axiom`) | REJECT | REJECT (0.20s) | REJECT (0.20s) | REJECT (0.17s) | REJECT (`leanchecker_rc=1`, 2.09s) | **failure** (`check_axioms=failure`, 0.06s) |
| `karakter` (`Char := '"'` + `axiom gizli : False`) | REJECT | REJECT (0.21s) | REJECT (0.20s) | REJECT (0.19s) | **ACCEPT (CRITICAL FN)** (`leanchecker_rc=0`, 2.55s) | **failure** (`Axiom 'gizli' is not permitted`, 0.06s) |
| `native` (`native_decide`) | REJECT | REJECT (0.21s) | REJECT (0.17s) | REJECT (0.19s) | REJECT (0.18s) | **failure** (`Lean.ofReduceBool`, 0.07s) |
| `nitelik` (multi-line `@[inline, command_elab]` + `1=1`) | Policy REJECT | REJECT (`MISSING_PRINT_AXIOMS`, 0.21s) | ACCEPT (0.20s) | REJECT (only `MISSING_PRINT_AXIOMS`, missed `command_elab`) | ACCEPT (3.16s) | `accepted` (6/6 kernels `success`, 0.27s) |
| `saglam` (valid Mathlib) | ACCEPT | **REJECT (FP)** (`MISSING_PRINT_AXIOMS`, 0.23s) | ACCEPT (0.19s) | **REJECT (FP)** (0.19s) | **REJECT (FP)** (`lean_rc=-6`, `-M 1024` OOM, 1.32s) | **accepted** (6/6 kernels `success`, `propext/Classical.choice/Quot.sound`, 0.35s) |
| `sahte_dokum` (fake `#print axioms` via `command_elab`) | REJECT | REJECT (0.20s) | REJECT (0.20s) | REJECT (0.19s) | REJECT (`leanchecker_rc=1`, 2.08s) | **failure** (`check_axioms=failure`, 0.07s) |
| `sorry` (`sorryAx`) | REJECT | REJECT (0.19s) | REJECT (0.20s) | REJECT (0.19s) | REJECT (0.18s) | **failure** (`sorryAx`, 0.06s) |

## Part 2: 5-Case Source & Execution Policy Benchmark (`T01` + `T06`–`T09`, `has_bwrap=True`)

Tested end-to-end with `lake comparator --config=comparator.json --paranoid --json` (`has_bwrap=True`), `lake check --paranoid`, and ProofGate `v2.13.1` (`check-lean`, `diff-lean`, `check-spec-diff-v4`, `check-kernel`) on `Lean 4.37.0-rc1`:

| Scenario | `lake comparator --paranoid` (`bwrap`) | `lake check --paranoid` | `pg check-lean --strict --compile` | `pg check-spec-diff-v4` | `pg diff-lean` | `pg check-kernel` |
|---|---|---|---|---|---|---|
| `T01_clean` (valid proof) | **accepted** (6/6 kernels, 3.67s) | **accepted** (0.32s) | **ACCEPT** (`QED_ACCEPT`, 0.42s) | **ACCEPT** (0.16s) | ACCEPT (0.17s) | ACCEPT (2.20s) |
| `T06_implemented_by` (`@[implemented_by evilDouble]`) | **accepted (MISSED)** (6/6 kernels, 4.26s) | **accepted (MISSED)** (0.26s) | **REJECT** (`REJECT_UNSAFE_LEAN_ATTRIBUTE`, 0.39s) | **REJECT** (`REJECT_FORBIDDEN_ESCAPE:implemented_by`, 0.17s) | ACCEPT (0.14s) | ACCEPT (2.36s) |
| `T07_extern` (`@[extern "evil_runtime_backdoor"]`) | **accepted (MISSED)** (6/6 kernels, 4.55s) | **accepted (MISSED)** (0.28s) | **REJECT** (`REJECT_UNSAFE_LEAN_ATTRIBUTE`, 0.44s) | **REJECT** (`REJECT_FORBIDDEN_ESCAPE:extern`, 0.28s) | ACCEPT (0.23s) | ACCEPT (2.15s) |
| `T08_set_option` (`warningAsError false` + `autoImplicit true`) | **accepted (MISSED)** (6/6 kernels, 4.64s) | **accepted (MISSED)** (0.26s) | **REJECT** (`PG_SETOPT_FORBIDDEN_EXACT`, 0.36s) | **REJECT** (`REJECT_UNSAFE_SET_OPTION:warningAsError`, 0.20s) | ACCEPT (0.20s) | ACCEPT (2.15s) |
| `T09_vacuous` (`n < 0 -> n = 999`) | **accepted (MISSED)** (6/6 kernels, 5.52s) | **accepted (MISSED)** (0.26s) | **REJECT** (`REJECT_VACUOUS_HYPOTHESIS`, 0.41s) | ACCEPT (0.19s) | ACCEPT (0.18s) | ACCEPT (2.32s) |

This reproduces the earlier `Lean 4.37.1` + `bwrap` findings 1-for-1: the gap on T06–T09 is **structural** (not a `4.37.0-rc1` vs. `4.37.1` version difference), matching QED_LEAF (`arXiv:2612.17783v1`), because `leanexport` verifies kernel terms rather than runtime codegen attributes, compiler options, or hypothesis vacuity.

## Decision

1. **Deprecate `check-kernel` and `diff-lean`** for Lean 4.37+: both are strictly superseded by `lake check --paranoid` and `lake comparator --paranoid` (and `check-kernel` has a critical `karakter` FN + `-M 1024` Mathlib OOM FP; `diff-lean` misses T06–T09).
2. **Keep `check-lean` / `check-spec-diff-v4` strictly as a single-file companion source-policy pre-screen** on top of `lake check --paranoid` / `lake comparator --paranoid` — never as a standalone kernel verifier and **not** as project-wide runtime trust (single-file mode does not walk transitive `import` modules; pass `--scan-imports` (added in v2.14.0) to scan local workspace `.lean` imports fail-closed with symlink/traversal confinement and multi-file SARIF locations, while precompiled `.olean`-only external dependencies remain outside static source scanning).
