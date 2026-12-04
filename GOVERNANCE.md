# Governance Policy

## Project Leadership and Maintainer Role
**ProofGate** and **WheelCap** are open-source verification and software supply-chain security tools maintained under the MIT License.

- **Project Lead / Maintainer:** Alp Albayrak (`@alpalbayrak91-boop`)
- **Scope:** Lean 4.36.0 specification-faithfulness gates (`--trust=0 -DwarningAsError=true`), zero-dependency Python AST static analyzers, PEP 770 CycloneDX 1.6 / SLSA v1.0 attestation emitters, and RFC 6962 / RFC 8785 cryptographic receipt verifiers.

## Decision-Making Process
1. **Consensus & Technical Review:** All changes enter via Pull Requests against `main`. Every PR must pass the full deterministic test suite (`python -m unittest discover -s tests`) and static zero-dependency checks.
2. **Fail-Closed Security Invariant:** No rule relaxation, axiom whitelist expansion (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`), or runtime `eval`/`exec` introduction may be merged without explicit maintainer sign-off and accompanying formal soundness proofs.
3. **Release Versioning:** Releases follow Semantic Versioning (`MAJOR.MINOR.PATCH`). Security patches and parser/gate hardening receive priority patch releases.

## Contributions and Community
- Bug reports, adversarial test fixtures, and documentation improvements are welcome via GitHub Issues and Pull Requests.
- Security vulnerabilities must follow the private disclosure process in `SECURITY.md`.
- Funding and sponsorship manifests are published in `funding.json` and `SPONSORS.md`.
