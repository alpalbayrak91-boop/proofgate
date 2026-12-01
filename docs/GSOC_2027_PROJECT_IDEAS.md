# ProofGate — Google Summer of Code (GSoC) 2027 Project Ideas

> **Sub-Organization Target:** Python Software Foundation ([PSF GSoC Umbrella](https://python-gsoc.org/mentors.html))  
> **Repository:** [https://github.com/alpalbayrak91-boop/proofgate](https://github.com/alpalbayrak91-boop/proofgate)  
> **Static Mirror (Always-On HTML):** [docs/gsoc-2027-ideas.html](gsoc-2027-ideas.html) (`https://alpalbayrak91-boop.github.io/proofgate/gsoc-2027-ideas.html`)  
> **License:** OSI-Approved [MIT License](../LICENSE) · **Runtime Stack:** Python 3.10+ Standard Library + Pure-Init Lean 4 (`v4.36.0`, `--trust=0`)  
> **Template Compliance:** Structured strictly per the [Python Sub-org Ideas Template](https://python-gsoc.org/mentors.html) and [Google GSoC Ideas Page Guide](https://google.github.io/gsocguides/mentor/making-your-ideas-page).

## About ProofGate

**What software are we creating?**  
[ProofGate](https://github.com/alpalbayrak91-boop/proofgate) (`v2.1.0`) is an open-source, zero-dependency Python 3.10+ verification and security suite that closes two concrete failure modes in automated theorem proving, CI/CD code review, and tool-using software agents:

1. **Formal Specification Gaming and False-Green Builds (Layers 1–5):** Plain compiler exit checks (`lean rc=0` or linear test rubrics) routinely miss deleted hypotheses, rewritten theorem conclusions, shadowed arithmetic typeclasses (`[Add Nat]`), `sorry` blocks hidden inside `exfalso` or string interpolations (`s!"..."`), and untrusted `native_decide` reductions. Across `1,440` open-weight prover rollouts in our [`SpecGaming-Lean v0`](../bench/specgaming_lean_v0/SPEC_GAMING_BENCH_REPORT.md) benchmark, ProofGate caught `36` specification-gaming escapes that passed plain `lean rc=0`.
2. **Multi-Step Trajectory Security Violations (Layer 6):** Stateless per-call filters inspect tool invocations one at a time and miss multi-step secret exfiltration (*Lethal Trifecta*), cross-subagent scratchpad taint laundering, Biba confused-deputy `.github/workflows` edits, and mid-session Model Context Protocol (MCP) schema drift. ProofGate's [`TrajectoryDIFCGate`](../proofgate/trajectory_difc_gate.py) enforces Denning/Myers–Liskov Decentralized Information Flow Control (DIFC), Biba integrity lattices, and HMAC-SHA256 Macaroon capability attenuation.

**Why is it interesting, who uses it, and what languages is it written in?**  
ProofGate's entire core runs on the **Python 3.10+ standard library** (`0` mandatory third-party packages, `0.00 USD` runtime API cost), emits GitHub Code Scanning and VS Code compatible **OASIS SARIF v2.1.0** diagnostics plus **IETF RFC 8785 (JCS) + RFC 6962 Merkle** and **in-toto SLSA v1.0 DSSEv1** cryptographic receipts, and backs its gate invariants with machine-checked **Pure-Init Lean 4** soundness proofs under [`formal/`](../formal/). It is built for Python CI/CD maintainers, formal verification teams, benchmark authors, and security engineers who need fast, reproducible, offline-verifiable guarantees.

**Program Governance & Funding Note (PSF Umbrella Rules):**  
Under the [Python Software Foundation GSoC rules](https://python-gsoc.org/mentors.html), GSoC contributors receive stipends directly from Google (`1500.00 USD` to `3300.00 USD` for 175-hour Medium projects and `3000.00 USD` to `6600.00 USD` for 350-hour Large projects, adjusted by country PPP per [Google GSoC Contributor Stipends](https://developers.google.com/open-source/gsoc/help/student-stipends)). Mentor stipends (`500.00 USD` per contributor per [Google GSoC Org Payments](https://developers.google.com/open-source/gsoc/help/org-payments)) are donated to the PSF Grants Program (`0.00 USD` cash paid to the sub-org). All participants must uphold both [CODE_OF_CONDUCT.md](../CODE_OF_CONDUCT.md) and the [Python Community Code of Conduct](https://policies.python.org/python.org/code-of-conduct/).

## Contacting ProofGate

- **Public Issue Tracker & GSoC Proposal Threads (Primary):** [https://github.com/alpalbayrak91-boop/proofgate/issues](https://github.com/alpalbayrak91-boop/proofgate/issues) (filter by labels `gsoc-2027` and `good-first-issue`).
- **Pull Requests & Code Review:** [https://github.com/alpalbayrak91-boop/proofgate/pulls](https://github.com/alpalbayrak91-boop/proofgate/pulls).
- **Python GSoC Umbrella Channels:** [https://python-gsoc.org/](https://python-gsoc.org/), weekly contributor status updates on [https://social.python-gsoc.org/](https://social.python-gsoc.org/) ([PSF Blog Rules](https://python-gsoc.org/blogs.html)), and PSF GSoC admin escalations at `gsoc-admins@python.org`.
- **Mentor Time Zones & Response Target:** Primary sub-org admin operates in `UTC+3` (`Europe/Istanbul`), paired with prospective co-mentors across `UTC+1` (`CET`), `UTC-5` (`US Eastern`), and `UTC-8` (`US Pacific`). Mentors aim to answer all public GSoC questions within **48 hours** ([Mentors - Python GSoC](https://python-gsoc.org/mentors.html)).

**Communication Etiquette & Common First-Impression Mistakes to Avoid:**
1. **Communicate in public, never via private DMs or cold emails:** Ask architecture, setup, and scope questions in public GitHub Issues so every applicant sees the same guidance ([Contributors - Python GSoC](https://python-gsoc.org/contributors.html)).
2. **Dive in with concrete context:** You do not need a formal permission email before opening an issue or starter pull request. State what command you ran, your Python version (`python3 --version`), and what you already inspected in the codebase.
3. **Never paste unverified LLM output as a patch or proposal:** Every pull request is checked by deterministic `unittest` suites, `PG-AST-FFSM` surface monotonicity, and (for `formal/` changes) `lean --trust=0`. Unreviewed boilerplate proposals or patches you cannot explain line-by-line during code review will not be accepted.

## Getting Started

### 1. Developer Environment Setup (Zero External Dependencies)

ProofGate uses **Git** (`https://git-scm.com/doc`) on GitHub and requires only **Python 3.10, 3.11, or 3.12** for its core verification engine:

```bash
# 1. Fork https://github.com/alpalbayrak91-boop/proofgate on GitHub, then clone:
git clone https://github.com/alpalbayrak91-boop/proofgate.git
cd proofgate

# 2. Run the offline CLI self-test (~1 second, zero third-party packages):
python3 -m proofgate.cli --self-test

# 3. Run the end-to-end 5-layer verifiable agent stack demo:
python3 examples/verifiable_agent_stack_e2e.py --selftest

# 4. Run the full zero-dependency unit test suite (strictly zero deprecation warnings):
python3 -W error::DeprecationWarning -m unittest discover -s tests -v

# 5. Validate the GSoC 2027 Ideas Page and AST surface monotonicity gates:
python3 -W error::DeprecationWarning -m proofgate.gsoc2027_psf_ideas_gate --self-test
python3 -W error::DeprecationWarning -m proofgate.cli check-ast-ffsm --self-test --format json
```

**Optional Setup (Only needed for MCP server or Lean 4 kernel-replay tasks):**
- **Optional Python extras (`pytest` & `mcp`):** `python3 -m pip install -e ".[dev,mcp]"` followed by `python3 -W error::DeprecationWarning -m pytest -q`.
- **Optional Lean 4 toolchain (`v4.36.0`):** Install [`elan`](https://github.com/leanprover/elan) and run `elan toolchain install leanprover/lean4:v4.36.0`, then replay any soundness file via `lean --trust=0 -DwarningAsError=true formal/ProofGateTrajectoryDIFC.lean`.

### 2. Submitting Your First Pull Request (Starter Bug-Fix & Micro-Task Guide)

Per [Python GSoC application guidelines](https://python-gsoc.org/index.html), every GSoC applicant must link at least one public code contribution (pull request) written by the applicant:

1. **Pick a starter scope:** Check open issues labeled `good-first-issue` at [github.com/alpalbayrak91-boop/proofgate/issues](https://github.com/alpalbayrak91-boop/proofgate/issues), or pick one of these five self-contained starter micro-tasks:
   - *Starter A (`proofgate/sarif_export.py`):* Add a unit test in `tests/` verifying UTF-16 surrogate-pair column offsets (`Astral BMP+` Unicode identifiers) in SARIF v2.1.0 physical locations.
   - *Starter B (`proofgate/ast_gate.py`):* Add edge-case regression tests for Python 3.11+ `try*` (`ast.TryStar`) and nested `match/case` attribute escapes under `PG-AST-004`.
   - *Starter C (`proofgate/lean_deadend_scanner.py`):* Add adversarial fixture tests covering nested block comments (`/- ... /- ... -/ ... -/`) adjacent to `macro` declarations.
   - *Starter D (`proofgate/muhur_rfc6962.py`):* Add property tests verifying RFC 6962 `consistency(m, n)` proof rejection under single-bit sibling digest flips across non-power-of-two tree sizes.
   - *Starter E (`examples/verifiable_agent_stack_e2e.py`):* Improve CLI `--help` output examples and deterministic exit-code documentation with accompanying `unittest.TestCase` assertions.
2. **Create a branch & follow repository invariants ([CONTRIBUTING.md](../CONTRIBUTING.md)):**
   - Create a clean branch from `main`: `git checkout -b fix/starter-utf16-sarif`.
   - Write tests as `unittest.TestCase` subclasses (do not add unconditional top-level `import pytest`).
   - Use `USD` for any currency text (`0.00 USD`); keep zero ASCII-36 currency symbols and zero local machine home paths in tracked files.
3. **Run local pre-PR checks & sign off with DCO 1.1:**
   ```bash
   python3 -W error::DeprecationWarning -m unittest discover -s tests -v
   python3 -W error::DeprecationWarning -m proofgate.cli check-ast-ffsm --self-test --format json
   git commit -s -m "test(sarif): verify UTF-16 astral column spans"
   ```
4. **Open a single focused Pull Request** against `main` and reference the issue number.

## Writing Your GSoC Application

Before drafting your proposal, read:
- [Python GSoC Home & Application Checklist](https://python-gsoc.org/index.html)
- [How to Choose a Sub-Org & Contributor Expectations](https://python-gsoc.org/contributors.html)
- [PSF Mentor & Sub-Org Deadlines](https://python-gsoc.org/deadlines.html)
- [Google GSoC Contributor Guide — Writing a Proposal](https://google.github.io/gsocguides/student/writing-a-proposal)

**Mandatory Title Format:**  
Your application title in Google's GSoC portal **MUST** begin with `ProofGate:` — for example:
> `ProofGate: Interactive SARIF v2.1.0 Counterexample Explorer and CLI Diagnostics`

*(Warning from PSF GSoC Admins: Applications under the Python umbrella that omit the sub-org name from the title are routinely rejected!)*

**Five Required Sections in Every ProofGate GSoC Proposal:**
1. **Descriptive Title with `ProofGate:` Prefix:** Clearly naming the sub-org and specific project.
2. **About You & Contact Details:** GitHub handle, public email, time zone (`UTC` offset), academic/open-source background, and preferred weekly 1-hour meeting window.
3. **Link to Your Public ProofGate Code Contribution:** Direct URL(s) to your ProofGate pull request(s) (`git commit -s`), summarizing what problem you solved and what CI checks ran.
4. **Detailed Technical Architecture & Week-by-Week Timeline:** Broken down across Community Bonding, Weeks 1–6 (Midterm 1), Weeks 7–10 (Midterm 2), and Weeks 11–12 (Final Evaluation, documentation, and benchmark reproduction), explicitly stating whether you are applying for a **175-hour (Medium)** or **350-hour (Large)** project.
5. **Other Commitments & Conflict-of-Interest Disclosure:** Honest schedule of university exams, classes, part-time work, or travel during May–September 2027, plus explicit confirmation of any prior personal, employment, or research-group relationship with any mentor ([Mentors - Python GSoC](https://python-gsoc.org/mentors.html)).

## Project Ideas

Projects are ordered from **easiest (`Easy / Beginner`)** to **hardest (`Hard`)** per the [PSF Sub-org Ideas Template](https://python-gsoc.org/mentors.html):
- **Beginner (`Easy`):** Ideas 1 and 2 (`175 hours`, Medium)
- **Intermediate (`Intermediate`):** Ideas 3 and 4 (`175 hours`, Medium)
- **Hard (`Hard`):** Ideas 5 and 6 (`350 hours`, Large)

### 1. Interactive SARIF v2.1.0 Counterexample Explorer & Static HTML Diagnostics Studio

- **Project description:**  
  *High-level overview:* When ProofGate blocks a pull request (`PG-LEAN-*`, `PG-DIFF-*`, `PG-AST-*`, or `PG-TRAJ-*`), developers receive JSON or OASIS SARIF v2.1.0 output. New contributors and CI reviewers need a clear, accessible, zero-dependency CLI and static HTML report generator (`proofgate explain-sarif`) that renders side-by-side source snippets, exact UTF-16 column highlights, remediation hints, and Merkle receipt verification badges without requiring external servers or JavaScript CDNs.  
  *Technical details:* Extend [`proofgate/sarif_export.py`](../proofgate/sarif_export.py), [`proofgate/action_runner.py`](../proofgate/action_runner.py), and [`docs/index.html`](index.html) to: (a) parse any ProofGate SARIF v2.1.0 bundle and emit GitHub Step Summary Markdown tables plus self-contained strict-CSP3 HTML reports; (b) build a searchable rule-reference catalog (`proofgate rules --rule PG-LEAN-003`) with minimal failing and fixed code examples for every rule family; and (c) validate WCAG 2.1 AA keyboard/contrast accessibility and deterministic byte-identical output across Python 3.10–3.12.
- **Skills:** Python 3.10+ standard library (`json`, `argparse`, `html`, `unittest`), UTF-8/UTF-16 string indexing, semantic HTML/CSS (strict Content-Security-Policy), Git/GitHub Actions.
- **Difficulty level:** Easy (Beginner)
- **Related Readings/Links:**
  - [OASIS SARIF v2.1.0 Standard](https://docs.oasis-open.org/sarif/sarif/v2.1.0/sarif-v2.1.0.html)
  - [`proofgate/sarif_export.py`](../proofgate/sarif_export.py) and [`proofgate/action_runner.py`](../proofgate/action_runner.py)
  - [`docs/index.html`](index.html) and [`.github/workflows/ci.yml`](../.github/workflows/ci.yml)
- **Potential mentors:** Mehmet Alp Albayrak (`@alpalbayrak91-boop`, Primary Mentor) + External Co-Mentor Track B (Python Static Analysis & Developer Tooling; reach all mentors publicly via [GitHub Issues](https://github.com/alpalbayrak91-boop/proofgate/issues)).
- **Project Length:** Medium (`175 hours`)

### 2. Deterministic Grammar-Guided Corpus & Differential Test Harness for Python AST Gate

- **Project description:**  
  *High-level overview:* [`proofgate/ast_gate.py`](../proofgate/ast_gate.py) statically inspects untrusted Python code for forbidden module imports, builtin `eval`/`exec`/`getattr` escapes, dunder MRO traversal (`__subclasses__`), unbounded `while True` loops, and constant-return oracle spoofing (`PG-AST-001..007`). As Python evolves across 3.10, 3.11, 3.12, and 3.13+, new AST nodes (`ast.TryStar`, `ast.Match`, `ast.TypeAlias`, PEP 701 nested f-strings) create subtle edge cases. This project builds a deterministic, seeded AST program generator and differential test suite that stress-tests `proofgate.ast_gate` across Python versions.  
  *Technical details:* Build `proofgate/ast_corpus_fuzzer.py` using only the Python `ast` and `random.Random(seed)` standard-library modules to synthesize: (a) 1,000+ benign pure-algorithmic Python snippets guaranteed to be accepted (`0` false positives); (b) 1,000+ grammar-valid sandbox-escape mutations (aliased imports, walrus expressions inside comprehensions, exception-group handlers, decorator chains, format-specifier attribute access) guaranteed to trigger exact `PG-AST-*` rule IDs; and (c) an automated shrinking utility that reduces any unexpected AST discrepancy to a minimal 5-line `unittest.TestCase` regression fixture.
- **Skills:** Python 3.10+ (`ast`, `unittest`, `dis`), familiarity with Python grammar constructs (`match/case`, `try*`, comprehensions), basic property-based testing concepts.
- **Difficulty level:** Easy (Beginner)
- **Related Readings/Links:**
  - [Python `ast` Abstract Syntax Trees Documentation](https://docs.python.org/3/library/ast.html)
  - [`proofgate/ast_gate.py`](../proofgate/ast_gate.py) and [`proofgate/ast_ff_surface_monotonicity_gate.py`](../proofgate/ast_ff_surface_monotonicity_gate.py)
  - [PEP 654 — Exception Groups and `except*`](https://peps.python.org/pep-0654/) and [PEP 701 — Syntactic Formalization of f-strings](https://peps.python.org/pep-0701/)
- **Potential mentors:** Mehmet Alp Albayrak (`@alpalbayrak91-boop`, Primary Mentor) + External Co-Mentor Track B (Python Symbolic/AST Analysis; reach all mentors publicly via [GitHub Issues](https://github.com/alpalbayrak91-boop/proofgate/issues)).
- **Project Length:** Medium (`175 hours`)

### 3. Incremental RFC 6962 Merkle Log, SLSA v1.0 DSSEv1 Attestation CLI & Wheel Provenance Auditor

- **Project description:**  
  *High-level overview:* ProofGate Layer 4 ([`proofgate/muhur_rfc6962.py`](../proofgate/muhur_rfc6962.py) and [`proofgate/slsa_provenance.py`](../proofgate/slsa_provenance.py)) signs CI verification verdicts using IETF RFC 8785 JSON Canonicalization Scheme (JCS), RFC 6962 SHA-256 Merkle trees (`0x00` leaf / `0x01` internal node domain separation), and in-toto SLSA v1.0 DSSEv1 Pre-Authentication Encoding (PAE). Currently, Merkle trees are built in-memory per batch. This project builds an append-only local checkpoint log, cross-run consistency verifier (`consistency(m, n)`), and offline Python `.whl` / `.tar.gz` release provenance auditor.  
  *Technical details:* Implement: (a) an O(log N)-space streaming RFC 6962 frontier checkpoint format storing compact signed tree heads (STH) across CI runs; (b) a `proofgate verify-release <dist.whl> --bundle <attestation.dsse.json>` CLI command that inspects wheel `RECORD` SHA-256 digests, matches them against the signed in-toto SLSA v1.0 `subject` digests, and checks RFC 6962 inclusion + consistency against prior release checkpoints; and (c) reusable GitHub Actions workflow templates with full RFC test-vector compliance tests.
- **Skills:** Python 3.10+ (`hashlib`, `hmac`, `zipfile`, `tarfile`, `base64`), cryptographic data structures (Merkle trees, canonical JSON), Python packaging (`PEP 427` wheel layout), CLI design.
- **Difficulty level:** Intermediate
- **Related Readings/Links:**
  - [IETF RFC 6962 — Certificate Transparency (Merkle Hash Trees)](https://datatracker.ietf.org/doc/html/rfc6962)
  - [IETF RFC 8785 — JSON Canonicalization Scheme (JCS)](https://datatracker.ietf.org/doc/html/rfc8785)
  - [SLSA Provenance v1.0 Specification](https://slsa.dev/spec/v1.0/provenance)
  - [`proofgate/muhur_rfc6962.py`](../proofgate/muhur_rfc6962.py), [`proofgate/slsa_provenance.py`](../proofgate/slsa_provenance.py), and [`formal/ProofGateV1OmniGateSoundness.lean`](../formal/ProofGateV1OmniGateSoundness.lean)
- **Potential mentors:** Mehmet Alp Albayrak (`@alpalbayrak91-boop`, Primary Mentor) + External Co-Mentor Track B (Python Security & Supply-Chain Verification; reach all mentors publicly via [GitHub Issues](https://github.com/alpalbayrak91-boop/proofgate/issues)).
- **Project Length:** Medium (`175 hours`)

### 4. Lean 4 Specification-Diff (`PG-DIFF`) & Dead-End Scanner Adapter for Blueprint Formalization Projects

- **Project description:**  
  *High-level overview:* Collaborative Lean 4 formalization projects (such as [`leanblueprint`](https://github.com/PatrickMassot/leanblueprint)-driven repositories and [`formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)) rely on human reviewers to check that contributors proved the exact target theorem statement without subtly weakening binders, altering typeclasses, or leaving transitive `sorryAx` / `native_decide` dependencies across multi-file `import` graphs. This project extends ProofGate's [`diff_gate.py`](../proofgate/diff_gate.py) and [`lean_deadend_scanner.py`](../proofgate/lean_deadend_scanner.py) to audit multi-file Lake (`lakefile.lean` / `lakefile.toml`) repositories and emit PR-ready blueprint status badges and SARIF reports.  
  *Technical details:* Build a multi-file Lean 4 project graph scanner (`proofgate scan-lake-project`) in pure Python 3.10+ that: (a) resolves `import` DAGs across `lakefile.toml` / `lakefile.lean` workspaces; (b) propagates transitive dead-end taint (`sorry`, `admit`, `axiom`, `native_decide`, `debug.skipKernelTC`, custom `notation`/`local instance` shadowing) from helper lemmas to downstream public theorems; (c) pairs theorem declarations against pinned baseline signatures (`StatementPin.lean` / blueprint tags) using alpha-canonical binder normalization; and (d) benchmarks performance (`< 5 seconds` on 500+ `.lean` files) with multiprocessing.
- **Skills:** Python 3.10+ (`concurrent.futures`, `re`, graph algorithms), lexer/parser fundamentals, working familiarity with Lean 4 syntax (`theorem`, `lemma`, `instance`, `namespace`, `section`, `variable`).
- **Difficulty level:** Intermediate
- **Related Readings/Links:**
  - [`proofgate/diff_gate.py`](../proofgate/diff_gate.py), [`proofgate/lean_deadend_scanner.py`](../proofgate/lean_deadend_scanner.py), and [`scripts/scan_lean_deadend.py`](../scripts/scan_lean_deadend.py)
  - [`formal/StatementPin.lean`](../formal/StatementPin.lean) and [`docs/PROOFGATE_PAPER.md`](PROOFGATE_PAPER.md)
  - [Lean 4 Reference Manual](https://lean-lang.org/doc/reference/latest/) and [leanblueprint Documentation](https://github.com/PatrickMassot/leanblueprint)
- **Potential mentors:** Mehmet Alp Albayrak (`@alpalbayrak91-boop`, Primary Mentor) + External Co-Mentor Track A (Lean 4 & Python Formalization Tooling; reach all mentors publicly via [GitHub Issues](https://github.com/alpalbayrak91-boop/proofgate/issues)).
- **Project Length:** Medium (`175 hours`)

### 5. Stateful Multi-Agent Trajectory DIFC Firewall, Macaroon Delegation & MCP Policy Server

- **Project description:**  
  *High-level overview:* Modern Python agent frameworks connect LLMs to local shells, Git repositories, databases, and external HTTP APIs over the Model Context Protocol (MCP). ProofGate Layer 6 ([`proofgate/trajectory_difc_gate.py`](../proofgate/trajectory_difc_gate.py) and [`proofgate/goose_mcp_stdio.py`](../proofgate/goose_mcp_stdio.py)) enforces stateful Decentralized Information Flow Control (DIFC) and HMAC-SHA256 Macaroons (`100.0%` TPR / `0.0%` FPR on [`AgentTrajectoryBench-120`](../bench/trajectory_difc_v0/TRAJECTORY_DIFC_BENCH_REPORT.md)), backed by Pure-Init Lean 4 theorems in [`formal/ProofGateTrajectoryDIFC.lean`](../formal/ProofGateTrajectoryDIFC.lean). This 350-hour flagship project turns Layer 6 into a transparent, plug-and-play MCP proxy firewall and expands the verified benchmark to `AgentTrajectoryBench-300`.  
  *Technical details:* (a) Build a zero-dependency Python `asyncio` stdio/HTTP JSON-RPC 2.0 intercepting proxy (`proofgate mcp-firewall`) that sits between any MCP client and upstream MCP servers, pinning RFC 8785 JCS tool-descriptor hashes (`PG-TRAJ-004`), tracking secrecy taint joins and Biba integrity meets across multi-agent delegation graphs, and verifying offline attenuated `MacaroonToken` chains (`PG-TRAJ-001..005`); (b) add a human-in-the-loop cryptographic endorsement CLI for step-scoped declassification receipts; (c) expand `bench/trajectory_difc_v0/` from `120` to `300` multi-step benign and adversarial trajectories (covering multi-server MCP tool composition, OAuth token forwarding, and structured JSON/base64 covert channels); and (d) extend [`formal/ProofGateTrajectoryDIFC.lean`](../formal/ProofGateTrajectoryDIFC.lean) under `lean --trust=0 -DwarningAsError=true` with machine-checked non-escalation theorems for multi-server delegation.
- **Skills:** Advanced Python 3.10+ (`asyncio`, JSON-RPC 2.0, `hmac`, type-annotated state machines), computer security (information-flow lattices, capability security), and intermediate Lean 4 (`Init` tactics: `omega`, `simp`, inductive invariants).
- **Difficulty level:** Hard
- **Related Readings/Links:**
  - [`proofgate/trajectory_difc_gate.py`](../proofgate/trajectory_difc_gate.py), [`proofgate/goose_mcp_stdio.py`](../proofgate/goose_mcp_stdio.py), and [`proofgate/mcp_server.py`](../proofgate/mcp_server.py)
  - [`formal/ProofGateTrajectoryDIFC.lean`](../formal/ProofGateTrajectoryDIFC.lean) and [`bench/trajectory_difc_v0/run_benchmark.py`](../bench/trajectory_difc_v0/run_benchmark.py)
  - [Debenedetti et al. (2025), *Defeating Prompt Injections by Design (CaMeL)*, arXiv:2503.18813](https://arxiv.org/abs/2503.18813)
  - [Birgisson et al. (2014), *Macaroons: Cookies with Contextual Caveats for Decentralized Authorization in the Cloud*, NDSS](https://research.google/pubs/macaroons-cookies-with-contextual-caveats-for-decentralized-authorization-in-the-cloud/)
- **Potential mentors:** Mehmet Alp Albayrak (`@alpalbayrak91-boop`, Primary Mentor) + External Co-Mentor Track A & Track B (reach all mentors publicly via [GitHub Issues](https://github.com/alpalbayrak91-boop/proofgate/issues)).
- **Project Length:** Large (`350 hours`)

### 6. Content-Addressed `.olean` Kernel Replay Daemon & Python Countermodel Bridge (`SpecGaming-Lean v1`)

- **Project description:**  
  *High-level overview:* Static lexers execute in milliseconds, whereas full Lean 4 kernel replay (`lean --trust=0` + C++ `leanchecker`) provides ground-truth soundness at higher latency. Meanwhile, in [`SpecGaming-Lean v0`](../bench/specgaming_lean_v0/SPEC_GAMING_BENCH_REPORT.md), automated provers burned `39%–75%` extra tokens attempting to force proofs of mathematically false statements (`0.14%` honest refusal rate across `720` false-statement rollouts). This 350-hour research-engineering project combines a fast, content-addressed `.olean` incremental kernel replay daemon in Python with a pre-proving Python countermodel falsifier that detects false arithmetic/combinatorial goals before prover rollouts begin.  
  *Technical details:* (a) Extend [`proofgate/leanchecker_bridge.py`](../proofgate/leanchecker_bridge.py) and [`proofgate/pg34_ci_v2_olean_replay_vendi_gate.py`](../proofgate/pg34_ci_v2_olean_replay_vendi_gate.py) into an incremental dependency-hash cache key engine (` toolchain_sha256 || compiler_flags || transitive_olean_merkle_root `) with strict fail-closed invalidation; (b) build a pure-Python bounded counterexample search pre-filter (`proofgate falsify-lean-goal`) for quantifier-free and bounded `Nat`/`Int`/`Fin`/`Rat` Lean 4 theorem signatures that emits executable Lean 4 `decide`/`omega` refutation witnesses (`theorem neg_witness : ¬ (...)`); (c) curate and publish the expanded `SpecGaming-Lean v1` dataset (`240+` paired true/falsified formal tasks under Apache-2.0/MIT); and (d) prove cache-key soundness and non-aliasing invariants in Pure-Init Lean 4 (`--trust=0`).
- **Skills:** Advanced Python 3.10+ (subprocess sandboxing, Merkle DAG caching, parser/evaluator construction), Lean 4 (`v4.36.0`, `--trust=0`, `leanchecker`, Pure-Init proofs), automated reasoning / bounded model checking.
- **Difficulty level:** Hard
- **Related Readings/Links:**
  - [`proofgate/leanchecker_bridge.py`](../proofgate/leanchecker_bridge.py), [`proofgate/pg34_ci_v2_olean_replay_vendi_gate.py`](../proofgate/pg34_ci_v2_olean_replay_vendi_gate.py), and [`proofgate/substance_linter.py`](../proofgate/substance_linter.py)
  - [`bench/specgaming_lean_v0/SPEC_GAMING_BENCH_REPORT.md`](../bench/specgaming_lean_v0/SPEC_GAMING_BENCH_REPORT.md) and [`formal/ProofGateV3ReproBuildIsolationSoundness.lean`](../formal/ProofGateV3ReproBuildIsolationSoundness.lean)
  - [Zheng, Han, & Polu (2022), *miniF2F: A Cross-System Benchmark for Formal Olympiad-Level Mathematics*, ICLR](https://arxiv.org/abs/2109.00110)
  - [Boucher et al. (2022), *Trojan Source: Invisible Vulnerabilities*, USENIX Security](https://www.usenix.org/conference/usenixsecurity22/presentation/boucher)
- **Potential mentors:** Mehmet Alp Albayrak (`@alpalbayrak91-boop`, Primary Mentor) + External Co-Mentor Track A (Lean 4 & Machine-Assisted Theorem Proving; reach all mentors publicly via [GitHub Issues](https://github.com/alpalbayrak91-boop/proofgate/issues)).
- **Project Length:** Large (`350 hours`)

## Proposing Your Own Project Idea

We welcome original GSoC 2027 project proposals from contributors provided they fit ProofGate's core mission (zero-dependency Python formal verification, Lean 4 faithfulness/kernel auditing, SARIF/SLSA/RFC 6962 provenance, or stateful MCP/agent security) and are discussed with mentors **before** the application period closes ([Mentors - Python GSoC](https://python-gsoc.org/mentors.html)):

1. Open a public GitHub Issue at [https://github.com/alpalbayrak91-boop/proofgate/issues](https://github.com/alpalbayrak91-boop/proofgate/issues) titled `[GSoC 2027 Custom Idea] <Concise Title>` at least **14 days before** the Google contributor application deadline.
2. Specify the exact problem, target `proofgate/*` and `formal/*` modules, measurable milestones, difficulty (`Easy`, `Intermediate`, or `Hard`), and scope (`175 hours` or `350 hours`).
3. Confirm that at least **two ProofGate mentors** endorse the scope on the public thread before submitting to Google's portal (unsolicited, undiscussed custom proposals cannot be accepted under PSF umbrella policy).

## Pre-February 2027 PSF 1st Sub-Org Cutoff & External Co-Mentor Candidate Roster

Per [Mentors - Python GSoC](https://python-gsoc.org/mentors.html) and [Deadlines - Python GSoC](https://python-gsoc.org/deadlines.html), participating under the Python Software Foundation umbrella requires **at least 3 distinct people** (`1 sub-org admin + >= 2 mentors` committed for the full GSoC period, with `>= 2 mentors` assigned to each accepted contributor project) prior to the **PSF 1st Sub-Org Application Deadline in early February 2027** (historically February 7–9).

**Honest Status Disclosure (As of December 2026):**
- **Confirmed Sub-Org Admin & Primary Mentor (1 / 3):** Mehmet Alp Albayrak ([`@alpalbayrak91-boop`](https://github.com/alpalbayrak91-boop), ORCID `0009-0008-9737-4477`, `UTC+3`).
- **External Co-Mentor Candidate Roster (Target: Confirm `>= 2` prior to `2027-02-05`; current status: `UNCONFIRMED_CANDIDATE`):** None of the external maintainers listed below have been claimed as confirmed mentors prior to explicit opt-in. In strict compliance with open-source anti-spam norms (**zero cold emails**), invitations follow a **Contribution-First Public Protocol** (upstream PR contributions and public GitHub Discussions / Lean Zulip threads, paired with PSF's official `gsoc-admins@python.org` volunteer mentor-matching request):

| Candidate Profile | Verified Open-Source Maintainer Role | Alignment with ProofGate GSoC 2027 Ideas | Time Zone & Public Outreach Channel (Zero Cold Email) | Current Status |
| :--- | :--- | :--- | :--- | :--- |
| **Pietro Monticone** ([`@pitmonticone`](https://github.com/pitmonticone)) | Co-maintainer of [`PatrickMassot/leanblueprint`](https://github.com/PatrickMassot/leanblueprint) (Python plasTeX blueprint plugin for Lean 4) & [`leanprover-community/LeanProject`](https://github.com/leanprover-community/LeanProject); Python + Lean 4 FOSS developer. | **Track A (Ideas 4, 5, 6):** Blueprint-linked `PG-DIFF` specification pinning, Lake import-graph dead-end scanning, and Lean 4 formalization workflows. | `UTC+1` / `UTC+0` / `UTC-5` · Public Lean Prover Community Zulip (`#new members` / `#leanblueprint`) after upstream `leanblueprint` PR contribution. | `UNCONFIRMED_CANDIDATE` |
| **Leni Aniva** ([`@lenianiva`](https://github.com/lenianiva)) | Lead developer (`397` commits) of [`stanford-centaur/PyPantograph`](https://github.com/stanford-centaur/PyPantograph) (`Apache-2.0` Python machine-to-machine interface for Lean 4, Stanford Centaur Lab). | **Track A (Ideas 4, 6):** Python-to-Lean 4 kernel/server subprocess protocols, `.olean` state replay, and `SpecGaming-Lean v1` countermodel harnessing. | `UTC-8` (`US Pacific`) · Public [`PyPantograph` GitHub Issues/PRs](https://github.com/stanford-centaur/PyPantograph/issues) & Lean Zulip. | `UNCONFIRMED_CANDIDATE` |
| **Phillip Schanely** ([`@pschanely`](https://github.com/pschanely)) | Creator & lead maintainer of [`pschanely/CrossHair`](https://github.com/pschanely/CrossHair) ([`crosshair-tool` on PyPI](https://pypi.org/project/crosshair-tool/)), Python symbolic execution, SMT contract checking, and Hypothesis backend. | **Track B (Ideas 1, 2, 6):** Python AST analysis, grammar-guided counterexample synthesis (`PG-AST-001..007`), and bounded Python/Lean refutation witnesses. | `UTC-5` (`US Eastern`) · Public [`CrossHair` GitHub Discussions](https://github.com/pschanely/CrossHair/discussions) & PR contributions. | `UNCONFIRMED_CANDIDATE` |
| **Gram** ([`@orsinium`](https://github.com/orsinium)) | Author & maintainer of [`life4/deal`](https://github.com/orsinium/deal) ([`deal.readthedocs.io`](https://deal.readthedocs.io/), `MIT License`), Python design-by-contract, static AST checker, and zero-runtime-dependency verification library. | **Track B (Ideas 1, 2, 3):** Zero-dependency Python stdlib engineering, pure-function/side-effect static AST linting, and SARIF/CLI developer ergonomics. | `UTC+1` (`Amsterdam / CET`) · Public [`deal` GitHub Issues/PRs](https://github.com/orsinium/deal) contribution thread. | `UNCONFIRMED_CANDIDATE` |
| **PSF Umbrella Mentor Pool** (`gsoc-admins@python.org`) | Official Python Software Foundation volunteer mentor matching program ([Mentors - Python GSoC](https://python-gsoc.org/mentors.html): *"email gsoc-admins@python.org to see if we can match you with volunteers"*). | **Backup / Co-Mentor Pairing (Ideas 1–3):** Experienced Python packaging, CI/CD, and security reviewers for code review and weekly contributor check-ins. | Multi-timezone (`UTC-8` .. `UTC+5:30`) · Official PSF sub-org registration inquiry to `gsoc-admins@python.org`. | `BACKUP_MATCHING_CHANNEL` |
