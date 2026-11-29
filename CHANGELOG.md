# Changelog

All notable changes to `proofgate` are documented in this file.

## [2.1.0] - 2026-11-29

### Added
- **Unified ProofGate v2.1.0 Release (`AstV3.2` + `RepoReuse v2.4.0` + `G77 v2.0.0` + `HRD v2.1.1` + `PG-34 CI v2/v4`):**
  - **`check-reporeuse` (`proofgate.reporeuse_iai_vendi_gate` v2.4.0):** Hardened Incumbent-as-Ingredient (`IaI`) AST symbol-reuse, duplicate-helper, and Quality-Weighted Vendi (`qVS_2`) diversity gate grounded in RepoReuse (https://arxiv.org/abs/2609.35357v1), DiversePlace (https://arxiv.org/abs/2611.34472v1), CreativeDC (https://arxiv.org/abs/2512.23601v2), and `qVS` (https://arxiv.org/abs/2405.02449v1). Closes all 16 bypass classes across `D8..D15`, including `D14a..D14d` (external `modcall` wildcard spoofing, `UnaryOp`/`BinOp` constant arithmetic dead branches, empty-PR `PyLong_CheckExact` `10000` bps exact integer typing, and function-local `ImportFrom` binding) and `D15a..D15d` (unrelated `ImportFrom` bare-leaf leakage & alias rebinding, PEP 634 `ast.Match` dead cases / post-wildcard / post-return statements, Python 3 comprehension scope isolation & alpha-canonical binder shadowing, and `try` unconditional-raise unreachable `else` branches).
  - **`check-ast-v3` (`proofgate.ast_v3_hardened_gate` v3.2.0 unified):** Merges `D11..D16` CPython semantic escape closures (`try/else`, `break`/`continue` loop liveness, walrus `NamedExpr`, `TypeAlias`/bound `TypeVar`, PEP 634 `MatchAs`/`MatchStar`/`MatchMapping` bindings, class-body scope non-leakage) with **GapScore** (https://arxiv.org/abs/2610.20162v2), **Vendi Attribution Score (`VAS_1`/`VAS_2`)** (https://arxiv.org/abs/2611.12871v1), and exact rational **Closed e-BH** (`e-Closure`, https://arxiv.org/abs/2610.35821v2).
  - **`check-g77` & `check-harness-rpc-durable` (`G77 v2.0.0` + `HRD v2.1.1`):** Adds SemantEq-ProofAudit (`D1..D7`), Entailment-Graph frontier verification, AuXSpec executable postcondition agreement, sign-aware dyadic `VS_2`/`qVS_2`, and INVENTA/JEVRSI/AutoQS durable RPC verification across CLI, GitHub Action (`action.yml`), SARIF v2.1.0 (`proofgate.sarif_export`), MCP (`proofgate.mcp_server`), and Goose stdio (`proofgate.goose_mcp_stdio`).
  - **Pure-Init Lean 4.36.0 Soundness Corpus Expanded to 317 Machine-Checked Theorems (`17` modules, `0` unproved axioms):** Adds `ProofGateRepoReuseV24Soundness.lean` (`16` theorems, `substance_bps = 10000`), `ProofGateRepoReuseCliSarifV23Soundness.lean` (`24`), `ProofGateRepoReuseCliSarifV2Soundness.lean` (`22`), `ProofGateAstV32CloudRunGapVendiSoundness.lean` (`23`), `ProofGateG77V2HardenedSoundness.lean` (`28`), `ProofGateG77SemantEqFrontierSoundness.lean` (`10`), `ProofGateInventaJevrsiAutoqsV2Soundness.lean` (`20`), and `ProofGateLiveG77HrdV21CloudRunSyncSoundness.lean` (`20`).

### Fixed
- Preserves PEP 562 lazy `validate_unique_feat_branch_slug` export in `proofgate/__init__.py` so `python3 -W error -m proofgate.cli` emits zero `RuntimeWarning` diagnostics.
- Enforces repository-wide zero literal `chr(36)` (`0.00 USD` notation) and zero host-path leakage across all modules, formal proofs, SARIF emitters, and documentation.

## [2.0.0] - 2026-11-28

### Added
- Six-layer verification architecture with Stateful Trajectory DIFC + HMAC-SHA256 Macaroons (`PG-TRAJ-001..005`), `AgentTrajectoryBench-120` (`60/60` adversarial TPR, `0/60` benign FPR), Lean 4 `.olean` kernel replay (`check-kernel`), `PG-34 CI v2/v4`, and Strict-CSP3 offline verification studio.
