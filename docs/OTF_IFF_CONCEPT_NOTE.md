# ProofGate — Open Technology Fund (OTF) Internet Freedom Fund Stage-1 Concept Note

- **Project Title:** ProofGate: Zero-Trust Formal Verification and Rate-Limit-Resilient Audit Spine for Internet Freedom Open-Source Software
- **Target Program:** [Open Technology Fund (OTF) — Internet Freedom Fund (IFF)](https://www.opentech.fund/funds/internet-freedom-fund/) ([Application Guidebook](https://docs.opentech.fund/otf-application-guidebook/our-funds-and-fellowships/internet-freedom-fund))
- **Requested Amount and Duration:** `90,000.00 USD` over `12 Months` (`4` quarterly verifiable milestones of `22,500.00 USD` each)
- **License:** MIT License (`100%` Open Source, `0.0000 USD` software or overage cost)
- **Live Technical Evidence Commit SHA:** [`31c15caaf511e1ffd4eaf3ded637e640f2c6398d`](https://github.com/alpalbayrak91-boop/proofgate/commit/31c15caaf511e1ffd4eaf3ded637e640f2c6398d)
  - **Lean 4.36.0 Soundness Proof (`8/8` universally quantified theorems, `0 sorryAx`, `0 Classical.choice`, `lean --trust=0` + `leanchecker`):** [`formal/BHAWhittle429Soundness.lean`](https://github.com/alpalbayrak91-boop/proofgate/blob/31c15caaf511e1ffd4eaf3ded637e640f2c6398d/formal/BHAWhittle429Soundness.lean) (`SHA-256: f58900ee0b68336fa1a9f404c5e050af0804998bb466431cc9acdff0f6655517`)
  - **Multi-Window UCB-Hazard Router and Reproducible Benchmark (`-92.18%` HTTP 429 throttling across 50 seeds x 360s):** [`tools/bha_whittle_router.py`](https://github.com/alpalbayrak91-boop/proofgate/blob/31c15caaf511e1ffd4eaf3ded637e640f2c6398d/tools/bha_whittle_router.py)
  - **Zero-Dependency Regression Suite (`8/8` `unittest.TestCase`):** [`tests/test_bha_whittle_router.py`](https://github.com/alpalbayrak91-boop/proofgate/blob/31c15caaf511e1ffd4eaf3ded637e640f2c6398d/tests/test_bha_whittle_router.py)

## 1. Problem and Threat Model

Censorship-circumvention, secure-messaging, and human-rights documentation projects increasingly depend on automated build pipelines, community CI mirrors, and open-weight code analysis endpoints. Three concrete failure modes threaten these open-source supply chains:

1. **Transitive Unverified Assumptions and Specification Gaming:** Machine-generated or refactored patches can introduce unverified kernel assumptions (`sorryAx`, `Classical.epsilon`, or option-override bypasses) or weaken formal specifications while keeping CI superficially green.
2. **Coordinated API Rate-Limit (`HTTP 429`) Exhaustion:** Verification meshes relying on free or community inference and mirror endpoints suffer cascading [RFC 9110](https://datatracker.ietf.org/doc/html/rfc9110) `HTTP 429` throttling across coupled request-per-minute (`RPM`), request-per-day (`RPD`), and token-per-minute (`TPM`) windows.
3. **Offline Build Provenance Gaps:** Mirror operators in network-restricted environments require compact, offline-verifiable build receipts without mandatory online transparency-log round-trips.

## 2. Proposed Open-Source Solution

[ProofGate](https://github.com/alpalbayrak91-boop/proofgate) provides a zero-dependency deterministic verification spine combining:

1. **Zero-Trust Lean 4.36.0 Kernel and Static Firewall (`INV-10`):** Compiles formal verification modules under `lean --trust=0 -DwarningAsError=true` plus C++ `leanchecker`, enforcing `set_option autoImplicit false`, full `#print axioms` coverage, and `0 sorryAx`.
2. **Formally Verified BHA-Whittle Multi-Window Router:** Couples bottleneck window headroom `min2 c_rpm (min2 c_rpd c_tpm)` with Beta-Bernoulli UCB hazard discounting `(u * (10000 - h_ucb) - pen * h_ucb)` and strict `Lock-80` zero-overage admission ([`formal/BHAWhittle429Soundness.lean`](https://github.com/alpalbayrak91-boop/proofgate/blob/31c15caaf511e1ffd4eaf3ded637e640f2c6398d/formal/BHAWhittle429Soundness.lean), [`tools/bha_whittle_router.py`](https://github.com/alpalbayrak91-boop/proofgate/blob/31c15caaf511e1ffd4eaf3ded637e640f2c6398d/tools/bha_whittle_router.py)). Across a 50-seed, 360-step multi-provider simulation, BHA-Whittle reduces mean `HTTP 429` errors from `287.88` to `22.52` (`92.18%` reduction) and raises mean net utility from `-57.18` to `+315.70` at `0.0000 USD` overage.
3. **Tamper-Evident Offline Receipts:** Emits [RFC 8785](https://datatracker.ietf.org/doc/html/rfc8785) canonical JSON and [RFC 6962](https://datatracker.ietf.org/doc/html/rfc6962) Merkle inclusion/consistency proofs alongside OASIS SARIF v2.1.0 reports.

## 3. Quarterly Milestones and Budget (`90,000.00 USD` Total)

| Milestone | Months | Deliverable (`MIT` Open Source) | Verification Criterion | Budget (`USD`) |
|---|---|---|---|---:|
| **M1** | `1-3` | Zero-Trust Lean 4.36.0 Kernel and Transitive Axiom Firewall (`INV-10`) | `lean --trust=0` + `leanchecker` transitive scanner + SARIF 2.1.0 CI action | `22,500.00 USD` |
| **M2** | `4-6` | BHA-Whittle Multi-Window Rate-Limit Resilient Verifier Mesh | `8/8` Lean 4 soundness theorems (`0 sorryAx`) + [RFC 9110](https://datatracker.ietf.org/doc/html/rfc9110) `Retry-After` / `ETag` router (`92.18%` 429 reduction, `0.0000 USD` overage) | `22,500.00 USD` |
| **M3** | `7-9` | [RFC 6962](https://datatracker.ietf.org/doc/html/rfc6962) Certificate Transparency and [RFC 8785](https://datatracker.ietf.org/doc/html/rfc8785) JCS Audit Logs | Offline-verifiable Merkle receipts for censorship-circumvention OSS builds | `22,500.00 USD` |
| **M4** | `10-12` | Independent Security Audit and 100-Repo Internet Freedom CI Rollout | Third-party red-team review, reproducible benchmark corpus, and 100 OSS repo integrations | `22,500.00 USD` |
| **TOTAL** | **`12`** | **Complete MIT Open-Source Delivery (`alpalbayrak91-boop/proofgate`)** | **Zero Proprietary Dependencies, `0.0000 USD` Cloud Overage** | **`90,000.00 USD`** |

## 4. Formal Soundness Summary (`formal/BHAWhittle429Soundness.lean`)

All `8` theorems are universally quantified over `Nat` (no `decide` finite-case shortcuts) and verified under Lean 4.36.0 `--trust=0 -DwarningAsError=true` and `leanchecker`:

| # | Theorem | Verified Property | Kernel Axioms (`#print axioms`) |
|---|---|---|---|
| 1 | `bha_cooldown_zero` | `now_s < cd -> index = 0` ([RFC 9110](https://datatracker.ietf.org/doc/html/rfc9110) `Retry-After` cooldown lock) | `none` (`0 sorryAx`) |
| 2 | `bha_overage_zero` | `0 < overage -> index = 0` (Zero-cash / zero-overage hard gate) | `none` (`0 sorryAx`) |
| 3 | `bha_ucb_hazard_antitone` | `h1 <= h2 -> index(h2) <= index(h1)` (Monotone decrease under rising 429 UCB hazard) | `[propext]` (`0 sorryAx`, `0 Classical.choice`) |
| 4 | `multi_window_headroom_monotone` | `r1<=r2 /\ d1<=d2 /\ t1<=t2 -> headroom(r1,d1,t1) <= headroom(r2,d2,t2)` | `none` (`0 sorryAx`) |
| 5 | `bha_multi_window_monotone` | `r1<=r2 /\ d1<=d2 /\ t1<=t2 -> index(r1,d1,t1) <= index(r2,d2,t2)` | `none` (`0 sorryAx`) |
| 6 | `bha_utility_monotone` | `u1 <= u2 -> index(u1) <= index(u2)` (Monotone in unit utility) | `none` (`0 sorryAx`) |
| 7 | `bha_penalty_antitone` | `pen1 <= pen2 -> index(pen2) <= index(pen1)` (Antitone in 429 penalty) | `[propext]` (`0 sorryAx`, `0 Classical.choice`) |
| 8 | `bha_bottleneck_window_bound` | `index <= (u * (10000 - h_ucb) - pen * h_ucb) * c_rpm` (RPM bottleneck upper bound) | `none` (`0 sorryAx`) |
