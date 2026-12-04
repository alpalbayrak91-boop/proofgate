# Governance Policy

This document defines the governance model, maintainer responsibilities, fail-closed security invariants, vulnerability response SLAs, release provenance, and succession policy for **ProofGate** and **WheelCap** (`https://github.com/alpalbayrak91-boop/proofgate`), maintained under the MIT License.

## 1. Project Leadership and Maintainer Roles

### Lead Maintainer (Core Steward)
- **Project Lead / Maintainer:** Alp Albayrak (`@alpalbayrak91-boop`, ORCID: `0009-0008-9737-4477`).
- **Scope:** Lean 4.36.0 specification-faithfulness gates (`--trust=0 -DwarningAsError=true`), zero-dependency Python AST static analyzers, PEP 770 CycloneDX 1.6 / SLSA v1.0 attestation emitters, and RFC 6962 / RFC 8785 cryptographic receipt verifiers.
- **Responsibilities:** Final merge authority on `main`, cryptographic release signing, security advisory triage, CI/CD gate stewardship, and onboarding of Core Maintainers.

### Core Maintainers (Committers)
- Contributors who demonstrate sustained, high-quality contributions across at least three merged pull requests (including stdlib `unittest` coverage and Lean 4 `--trust=0` verification where applicable) may be invited by the Lead Maintainer to serve as Core Maintainers.
- Core Maintainers hold issue/PR triage authority and participate in consensus review of breaking changes, OASIS SARIF v2.1.0 schema updates, and security advisories.

## 2. Decision-Making Process and Fail-Closed Invariants

1. **Consensus & Technical Review:** All changes enter via Pull Requests against `main`. Every PR must pass the full deterministic test suite (`python -m unittest discover -s tests`) and static zero-dependency checks.
2. **Fail-Closed Security Invariant:** No rule relaxation, axiom whitelist expansion (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`), or runtime `eval`/`exec` introduction may be merged without explicit maintainer sign-off and accompanying formal soundness proofs.
3. **Architectural or Breaking Changes:** Breaking CLI/schema changes require a public GitHub Issue or RFC pull request with at least a 72-hour comment window and lazy consensus among active Maintainers.

## 3. Security Governance and Vulnerability Response SLAs

- Security vulnerabilities must follow the private disclosure process via GitHub Security Advisories in `SECURITY.md`.
- **Target Response SLAs:**
  - Initial acknowledgement: within **48 hours**.
  - Triage and severity assessment (CVSS / SARIF classification): within **5 business days**.
  - Coordinated fix and advisory publication: within **30 days** for High/Critical findings.

## 4. Release Versioning and Provenance

- Releases follow Semantic Versioning (`MAJOR.MINOR.PATCH`). Security patches and parser/gate hardening receive priority patch releases.
- Every release tag must pass the full Python 3.10-3.12 test matrix, zero-warning Lean 4 kernel replay (`#print axioms` restricted to standard axioms, zero `sorryAx`), and citation metadata checks (`CITATION.cff`).

## 5. Succession and Continuity

- If the Lead Maintainer is inactive or unreachable for more than **90 consecutive days**, active Core Maintainers may nominate a successor steward by majority vote in a public GitHub Issue.
- Because ProofGate and WheelCap are MIT-licensed with zero proprietary runtime dependencies (`dependencies = []`), any community member may also fork and continue stewardship.

## 6. Contributions, Sponsorship, and Code of Conduct

- Bug reports, adversarial test fixtures, and documentation improvements are welcome via GitHub Issues and Pull Requests in accordance with `CONTRIBUTING.md`.
- All project spaces are governed by `CODE_OF_CONDUCT.md`.
- Funding and sponsorship manifests are published in `funding.json` and `.github/FUNDING.yml`.
