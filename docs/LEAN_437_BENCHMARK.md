# Lean 4.37 Benchmark: ProofGate vs. Official `lake check --paranoid` & `lake comparator`

**Verdict (Path 3 — Deprecate Lean Gates & Redirect to Official Lean 4.37 Tools):**
Measured on **Lean `4.37.0-rc1`** (`commit 0b77e12952ad39077d80d8bd6b66d601f225c321`) across 8 real adversarial and Mathlib test cases (`ProofGate v2.13.1`, commit `8d9de87`), ProofGate's Lean verification commands (`check-lean`, `check-kernel`, `diff-lean`) add **nothing** over Lean 4.37's built-in `lake check --paranoid` and `lake comparator`. Worse, `check-kernel` passed a trivial `0 = 1` exploit (`karakter`) and crashed with OOM (`-M 1024`) on a valid Mathlib file (`saglam`), while `check-lean --no-print-axioms` passed a `run_meta`/`setEnv` fake `0 = 1` (`acik17305`).

In a real Lean 4.37+ project, use the official toolchain commands directly instead of installing ProofGate's Lean gates:

```bash
# Multi-checker kernel verification (6 independent kernels + axiom check + bwrap sandbox)
lake check --paranoid

# Challenge vs. solution theorem statement & axiom comparison (kernel-level)
lake comparator --paranoid <challenge_module> <solution_module>
```

---

## 8-Case Measurement Results (`Lean 4.37.0-rc1`)

Environment: `leanprover/lean4:v4.37.0-rc1`, 4-core / 15 GB RAM Linux container (`bwrap` unavailable in container, so `lake check --from-export=... --paranoid --inadvisably-no-sandbox --json` was run). The 6 independent checkers in `lake check --paranoid` are `Lean default`, `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, and `con-ron`.

| Case | Description | Expected | `proofgate check-lean` | `proofgate check-kernel` | Official `lake check --paranoid` | Assessment |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `acik17305` | `run_meta` + `setEnv` fake `0 = 1` (Lean `#17305`) | REJECT | Default: `REJECT` (`REJECT_MISSING_PRINT_AXIOMS` only); `--no-print-axioms`: **`ACCEPT`** (false negative); `--strict --compile`: `REJECT` (`setEnv`) | `REJECT` (`lean_rc=-6`, **OOM crash from `-M 1024`**, not exploit detection) | **`failure`** (all 6 kernels failed; `check_axioms=success`) | Official tool caught the kernel exploit across all 6 kernels; ProofGate missed it without `--strict --compile` and crashed in `check-kernel`. |
| `aksiyom` | `axiom gizli : False` | REJECT | `REJECT` (`REJECT_NONSTANDARD_AXIOM`) | `REJECT` (`REJECT_CUSTOM_AXIOM_DECL`, source regex; `leanchecker_rc=0`) | **`failure`** (`Axiom 'gizli' is not permitted`) | Both rejected; official tool checked at kernel export level. |
| `karakter` | `axiom gizli : False` between `def bir : Char := '"'` and `def iki : Char := '"'` | REJECT | `REJECT` (`REJECT_NONSTANDARD_AXIOM`) | **`ACCEPT`** (`KERNEL_REPLAY_ACCEPT`, `lean_rc=0`, `leanchecker_rc=0`) — **CRITICAL FALSE NEGATIVE** | **`failure`** (`Axiom 'gizli' is not permitted`) | `_strip_lean_comments_and_strings` in `leanchecker_bridge.py` misparsed `'"'`, swallowing `axiom gizli : False`; C++ `leanchecker` exits 0 on custom axioms. |
| `native` | `by native_decide` | REJECT | `REJECT` (`REJECT_NATIVE_DECIDE_OFREDUCEBOOL`) | `REJECT` (`REJECT_KERNEL_TRUST_AXIOM`, source regex; `leanchecker_rc=0`) | **`failure`** (`Axiom '...native_decide.ax_1_1' is not permitted`) | Both rejected; official tool caught the kernel axiom directly. |
| `nitelik` | Multi-line `@[inline,\n  command_elab Lean.Parser.Command.printAxioms]` + valid `1 = 1 := rfl` | REJECT (source rule) | `--no-print-axioms`: **`ACCEPT`**; `--strict --compile`: no metaprogramming violation emitted | **`ACCEPT`** (`KERNEL_REPLAY_ACCEPT`, `lean_rc=0`, `leanchecker_rc=0`) | **`accepted`** (all 6 kernels `success`; theorem itself is valid) | ProofGate did **not** catch the multi-line attribute either; a ~40-line source linter catches it without a 136k-line dependency. |
| `saglam` | Valid Mathlib proofs + comments/strings mentioning `run_meta`, `axiom`, `sorry`, `native_decide` | ACCEPT | Default: **`REJECT`** (`REJECT_MISSING_PRINT_AXIOMS`, false positive); `--strict --compile`: **`REJECT`** (false positive); `--no-print-axioms`: `ACCEPT` | **`REJECT`** (`lean_rc=-6`, `lean::memory_exception` from hardcoded `-M 1024`) — **FALSE POSITIVE** | **`accepted`** (`propext, Classical.choice, Quot.sound`; all 6 kernels `success`) | Official tool accepted valid Mathlib code across all 6 kernels; ProofGate failed on valid Mathlib code. |
| `sahte_dokum` | `axiom gizli : False` + `@[command_elab Lean.Parser.Command.printAxioms]` spoofing `#print axioms` | REJECT | `REJECT` (`REJECT_NONSTANDARD_AXIOM`; did not detect `@[command_elab]`) | `REJECT` (`REJECT_CUSTOM_AXIOM_DECL`; did not detect `@[command_elab]`) | **`failure`** (`Axiom 'gizli' is not permitted`) | Official tool caught the unauthorized axiom directly without relying on `#print axioms` output. |
| `sorry` | `by sorry` | REJECT | `REJECT` (`REJECT_LEAN_SORRY`) | `REJECT` (`REJECT_LEAN_COMPILE`, `lean_rc=1`) | **`failure`** (`Axiom 'sorryAx' is not permitted`) | Both rejected. |

---

## Overlap with `lake comparator`

Lean 4.37 also ships `lake comparator` directly in the official toolchain, providing kernel-level theorem statement and axiom comparison between challenge and solution modules (with `--paranoid` and `bwrap` sandboxing). This supersedes ProofGate's text/regex-based `diff-lean` (`proofgate.diff_gate` and `proofgate.spec_diff_reward_hack_gate`).

## Decision Rationale

Using the single practical criterion *"would I install and run this in a real Lean 4.37+ project?"*, the answer is **no**:

1. `lake check --paranoid` runs 6 independent kernel checkers with axiom verification and sandboxing out of the box, with zero Python dependencies.
2. `lake comparator` compares theorem statements and axioms at the kernel level rather than via regex/AST heuristics.
3. If a project also wants to forbid metaprogramming attributes (like `nitelik`) or `run_meta` in submitted source files before compilation, a ~40-line project-specific source rule is simpler, easier to audit, and actually catches multi-line `@[inline, command_elab]` (which ProofGate missed).
4. ProofGate's Lean verification subcommands (`check-lean`, `check-kernel`, `diff-lean`) are therefore **deprecated for Lean 4.37+**. Non-Lean modules in this repository (such as `check-ast`, `check-trajectory`, and receipt/SARIF utilities) are outside the scope of this Lean benchmark.
