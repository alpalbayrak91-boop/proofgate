# Dual-Track & O(1)-RAM Streaming Verified LRAT Gate (`proofgate check-lrat`)

## Overview

`proofgate check-lrat` (backed by `proofgate.lrat_checker` and `proofgate.lrat_dual_track`) provides a fail-closed, dual-track UNSAT certificate gate supporting uncompressed, `.gz`, and `.xz` DIMACS CNF formulas paired with ASCII `.lrat` or LEB128 Binary-LRAT (`.blrat`) certificates:

1. **O(1)-RAM Streaming CLI & Compression Support** (`verify_lrat_stream_files`):
   - Accepts either positional arguments (`proofgate check-lrat formula.cnf.gz proof.blrat.xz`) or explicit flags (`--cnf`, `--proof`), rejecting ambiguous mixed specification fail-closed.
   - Transparently streams uncompressed, `.gz`, and `.xz` inputs without loading `>64 MiB` proof archives into Python memory (`16 GiB` stream ceiling on the CakeML track; `64 MiB` ceiling on the zero-binary Python stdlib track).
   - Emits dual on-disk (`cnf_sha256`, `proof_sha256`) and decompressed-content (`cnf_content_sha256`, `proof_content_sha256`) SHA-256 digests in JSON and OASIS SARIF v2.1.0 outputs.
2. **Native LEB128 Binary-LRAT Framing & Streaming Pre-Gate** (`pregate_blrat_stream`, `validate_binary_lrat_framing`, `decode_binary_lrat_to_ascii`, `ascii_lrat_to_binary`):
   - Enforces canonical `<= 64`-bit LEB128 encoding (`M04`, `M05`), strictly monotone step IDs (`M06`), explicit `0x00` record terminators (`M03`, `M09`), trailing-record rejection after empty-clause derivation (`M08`), and two-bitset clause deletion tracking (`defined_bits` always rejecting undefined/gap IDs `M10`, plus `active_bits` under `--strict-deletions` rejecting double deletions `T09`).
   - Uses zero-byte self-synchronization of canonical non-zero LEB128 (`bytes.translate` + `memchr`/`memmem`) to pre-validate multi-megabyte binary streams at C speed in pure Python stdlib.
3. **Streaming ASCII-to-BLRAT Transcoder & Format-Confusion Defense** (`ascii_to_blrat_stream`, `convert_ascii_to_blrat_file`, `validate_ascii_lrat_framing`):
   - `--convert-blrat-out <out.blrat[.gz|.xz]>` transcodes ASCII `.lrat(.gz/.xz)` into canonical Binary-LRAT in O(1) RAM after full DIMACS CNF (`T11`, `T12`) and proof policy validation.
   - Prevents `proof_format="ascii"` format-confusion bypasses against `cake_lpr` (`ASCII_LRAT_FORMAT_MISMATCH_BINARY_CONTENT`) and enforces `--require-pure-rup` (`T14`) and `--forbid-extension-vars` (`M15`) before spawning any external binary.
4. **Strict CakeML Verdict, Equisatisfiable Pure-RUP Guard & Archive/Process Isolation** (`_write_pure_rup_guarded_cnf`, `MAX_LRAT_CLAUSE_ID`, `active_bits` hint gate):
   - Enforces exact `--require-pure-rup` parity on the CakeML track via an O(1)-RAM equisatisfiable guard-clause transformation (`p cnf V+1 M+2V` with `(-v V+1 0)` / `(v V+1 0)` and `+2V` shifted proof IDs after pre-gate active-hint validation), closing vacuous-RAT bypasses (`pure_rup_verified` is `true` on CakeML runs only when `--require-pure-rup` is enforced).
   - Caps clause/step IDs at `MAX_LRAT_CLAUSE_ID` (`268,435,455`) and ASCII line lengths at `32 MiB` before bitset growth, validates all hints against `active_bits` prior to committing the current step ID, and supports strict UTF-8 comments (`c ...`) and top-level `d ... 0` ASCII deletions.
5. **Strict CakeML Verdict & Binary-Pin Boundary** (`verify_lrat_with_cake_backend`):
   - Supports `--backend auto|python|cake_lpr|cake_lsr` (streaming verified Binary-LRAT directly into `cake_lsr -- <verified_cnf>` over `stdin`), optional `--cake-sha256 <64hex>` pre-spawn binary pinning (`M16`), and `--cml-heap-mib`.
   - Neutralizes CakeML `returncode == 0` CI fail-open behavior on invalid proofs by accepting **only** `returncode == 0`, empty `stderr`, and exact `s VERIFIED UNSAT` `stdout` (`exit_code=2` otherwise), while maintaining `qed_accept_allowed=False`.

## CLI Usage

```bash
# 1. Zero-setup built-in self-test (Pure-RUP, RAT/BVA, Binary-LRAT M03, strict deletions)
proofgate check-lrat --self-test

# 2. Verify compressed CNF + Binary-LRAT (or ASCII LRAT) with Pure-RUP & strict deletions
proofgate check-lrat formula.cnf.gz proof.blrat.xz \
  --backend auto \
  --require-pure-rup \
  --strict-deletions \
  --sarif-out report.sarif

# 3. Pin CNF, proof, and HOL4/CakeML cake_lsr binary SHA-256 digests in CI
proofgate check-lrat \
  --cnf formula.cnf.xz \
  --proof proof.lrat.gz \
  --backend cake_lsr \
  --cnf-sha256 <64-hex> \
  --proof-sha256 <64-hex> \
  --cake-sha256 <64-hex>

# 4. Transcode a multi-megabyte ASCII .lrat.gz into compact canonical .blrat.xz in O(1) RAM
proofgate check-lrat formula.cnf.gz proof.lrat.gz \
  --convert-blrat-out proof.blrat.xz
```

## Empirical Security & Performance Findings

Evaluated against `lrat-check` (reference C), `cake_lpr` (HOL4/CakeML), and `cake_lsr` (HOL4/CakeML streaming binary) across `M01..M16` adversarial mutations, `>64 MiB` (`69.7 MiB`) streaming regression tests, and real Erdős #643 compressed `.cnf.gz` + `.lrat.gz` certificates:

- **CakeML `raw_rc=0` CI Fail-Open Closed:** Both `cake_lpr` and `cake_lsr` exit with status `0` on invalid proofs while writing diagnostics to `stderr`. ProofGate rejects any non-empty `stderr` or missing `s VERIFIED UNSAT` token with `exit_code=2`.
- **M03 Truncated Hint-Terminator Strictness:** Stripping the final `0x00` hint terminator from a Binary-LRAT proof is tolerated at EOF by raw `cake_lpr` and `cake_lsr`, whereas ProofGate rejects it pre-spawn with `BINARY_LRAT_TRUNCATED_HINTS`.
- **Format-Confusion & Policy Defense (`M14`..`M16`, `T09`..`T14`):** Binary proofs passed under `--proof-format ascii`, CNF clause-count/variable mismatches, BVA extension variables under `--forbid-extension-vars` or `--require-pure-rup`, double deletions under `--strict-deletions`, and mismatched `--cake-sha256` pins all fail closed with `exit_code=2` before backend verdict acceptance.
- **Large-Proof Streaming Throughput:**
  - `4.54 MB` C60 fullerene UNSAT proof (`2.27 MB` Binary-LRAT): `331.7 ms` via wrapped `cake_lsr` (vs. `339.6 ms` for C `lrat-check`).
  - `28,198`-step Erdős #643 `.cnf.gz` + `.lrat.gz` proof (`1,506` RAT steps + BVA extension variables): verified end-to-end via O(1)-RAM ASCII-to-BLRAT `cake_lsr` streaming in `< 0.9 s` (and rejected at line 110 in `20 ms` when `--require-pure-rup` is enforced).
  - `69.7 MiB` (`> 64 MiB`) `.blrat.gz` stream: pre-gated and piped in bounded O(1) memory (`< 24 MiB` RSS delta).

## Verification

```bash
# Zero-dependency stdlib + CLI & streaming contract (23 tests)
python3 -B -O -W error -m unittest tests.test_lrat_dual_track_contract tests.test_cli_check_lrat -v

# Strict live HOL4/CakeML contract (requires cake_lpr and cake_lsr on PATH; 0 skipped)
PROOFGATE_REQUIRE_LIVE_CAKE=1 python3 -B -O -W error -m unittest tests.test_lrat_dual_track_contract -v
```

## Blind-Spot Hardening (B1..B4)

- **B1 (`cake_lsr` / `cake_lpr` Process Group & Early-Pipe Abort)**: Backends execute inside a dedicated session/process group (`start_new_session=True` + `os.killpg` cleanup), forward `--CML_HEAP_SIZE=<MiB>` when supported by `basis_ffi.c` or non-default, cap stdout/stderr buffering at 64 KiB (`BACKEND_STDOUT_OVERFLOW`), abort streaming immediately on `BrokenPipeError`/timeout without `prf_stream.close()` thread races, and reject spoofed early `rc=0` exits that close `stdin` before EOF (`BACKEND_PIPE_CLOSED_EARLY`).
- **B2 (`--convert-blrat-out` Pre-Commit Pin & Target Preservation)**: `--cnf-sha256`, `--proof-sha256`, and `--expected-add-steps` are verified prior to `os.replace` over unpredictable `O_EXCL | O_NOFOLLOW` temporary files, preserving any pre-existing target file byte-for-byte on failure and rejecting directory, symlink, or input-aliasing output paths.
- **B3 (Strict Single-Member `.gz`/`.xz` & Decompressed Byte Budget)**: Incremental `zlib.decompressobj` and `lzma.LZMADecompressor` enforce canonical single-member compressed streams (rejecting trailing garbage, trailing NUL padding, and multi-member concatenation) while enforcing `--max-bytes` on decompressed stream output.
- **B4 (SARIF v2.1.0 Artifact & Driver Provenance)**: `to_lrat_sarif_210` classifies `failure_target` (`cnf`, `proof`, `backend`), binds primary `locations[0]` and per-artifact `hashes` without cross-attributing CNF failures to `proof_uri`, and emits backend-accurate `tool.driver.name`.
