# Contributing to ProofGate

Thank you for contributing to ProofGate (`alpalbayrak91-boop/proofgate`), an OSI-licensed (`MIT License`) zero-dependency Python 3.10+ and Pure-Init Lean 4 (`--trust=0`) formal verification and trajectory security toolkit.

Prospective Google Summer of Code (GSoC) 2027 contributors applying under the Python Software Foundation (PSF) umbrella should also read [docs/GSOC_2027_PROJECT_IDEAS.md](docs/GSOC_2027_PROJECT_IDEAS.md) and our [CODE_OF_CONDUCT.md](CODE_OF_CONDUCT.md) alongside the [Python Community Code of Conduct](https://policies.python.org/python.org/code-of-conduct/). For maintainer roles, consensus rules, security response SLAs, and succession stewardship, see [GOVERNANCE.md](GOVERNANCE.md).

## 1. Developer Certificate of Origin (DCO 1.1)

No Contributor License Agreement (CLA) is required. Sign off every commit with `git commit -s` so each commit carries a `Signed-off-by: Full Name <email>` trailer confirming your right to contribute under the MIT License.

## 2. Local Setup and Verification Workflow

ProofGate runs on Python 3.10, 3.11, and 3.12 using only the Python standard library for core verification:

```bash
git clone https://github.com/alpalbayrak91-boop/proofgate.git
cd proofgate
python3 -m proofgate.cli --self-test
python3 -W error::DeprecationWarning -m unittest discover -s tests -v
python3 -W error::DeprecationWarning -m proofgate.cli check-ast-ffsm --self-test --format json
python3 -W error::DeprecationWarning -m proofgate.gsoc2027_psf_ideas_gate --self-test
```

Optional extras (`mcp` and `dev`) and optional Lean 4 (`leanprover/lean4:v4.36.0`) kernel replay:

```bash
python3 -m pip install -e ".[dev,mcp]"
python3 -W error::DeprecationWarning -m pytest -q
lean --trust=0 -DwarningAsError=true formal/ProofGateTrajectoryDIFC.lean
```

## 3. Repository Hygiene and Pull Request Discipline

1. Open a focused topic branch (`fix/<issue-slug>` or `feat/<feature-slug>`) from `main`.
2. Keep at most one active pull request per contributor workstream; fold follow-up review fixes into the same pull request.
3. Ensure all new tests inherit from `unittest.TestCase` without unconditional top-level third-party test imports so stdlib `unittest discover -s tests` succeeds in clean environments.
4. Express monetary or cloud budget quantities strictly with the `USD` code (for example `0.00 USD`), never currency symbols, and never commit secrets, tokens, or local user home paths.
5. For formal Lean 4 modules under `formal/`, include `set_option autoImplicit false`, `set_option warningAsError true`, and `#print axioms` checks confirming no `sorryAx` or custom `axiom` declarations.

## 4. Generative AI Transparency Policy

Every pull request and commit must rely on deterministic `unittest` and Lean 4 kernel verification rather than unverified generative output. Include an explicit commit trailer alongside `Signed-off-by`:

- `GenAI-Use: none` for purely manual human-authored commits, or
- `GenAI-Use: assistive-disclosed` paired with `GenAI-Scope: <concise-scope>` after human line-by-line review and local test verification.
