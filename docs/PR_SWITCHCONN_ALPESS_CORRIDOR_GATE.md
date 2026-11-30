# PR Bundle: SwitchConn-Gate k=1 Matroid Intersection & Alpess Corridor Backup Router

- **Package:** `FLEX-202611290432-E9C3AA` (packaging `KOTA-K4-keremp309-202611290335` / `IS-AKEREMP-F825B7` / `V15-TUR-20261129043220-E1C351`)
- **Topic:** `KONU-4-ONCU-ARGE-VITRIN`
- **Repository:** `alpalbayrak91-boop/proofgate` (zero-dependency standalone module)
- **Compliance:** KURAL-3 (0 `chr(36)` bytes across all PR files, USD only), 0 external dependencies, 0.0000 USD extra cost.

## 1. PR Files

1. `proofgate/switchconn_alpess_corridor_gate.py`
   - Exact Edmonds Matroid Intersection (`M1` Graphic Matroid cap `M2` k=1 Port-Partition Matroid) with strong-duality rank certificate `|I*| == r1(A*) + r2(E - A*)`.
   - Zero-preserving order-2 Vendi Score `VS_2` over rainbow spanning tree Jaccard kernel + greedy diverse backup portfolio selector.
   - Self-contained `Decimal(ROUND_HALF_UP)` Alpess Law-as-Math v3.0 continuous hinge tariff (`P_baz(d) = B + r * max(0, d - D)`) + Veron `k >= 3` BFT pricing consensus (bit-for-bit parity with `BLG-BF595DAC` / live PG17).
   - OASIS SARIF v2.1.0 exporter (`SWC001_RANK_OBSTRUCTION`, `SWC002_SPLIT_LEG_ARBITRAGE_GAP`, `SWC003_CORRIDOR_FAILOVER_CERTIFIED`) with deterministic SHA-256 receipt (`receipt_sha256`) and CLI.
2. `formal/SwitchConnGateMatroidRankSoundness.lean`
   - Pure `Init` Lean 4.36.0 (`0` imports, `set_option autoImplicit false`, `set_option warningAsError true`, `0` incomplete proofs, `0` warnings).
   - 19/19 theorems proved and verified with `#print axioms` (only standard `[propext, Classical.choice, Quot.sound]`).
3. `tests/test_switchconn_alpess_corridor_gate.py`
   - Standalone `unittest` / `pytest` suite covering `K_4`, mixed graphic+partition obstruction, Marmara-Anatolia baseline/failover/outage, 50.25 km PG17 parity (`42.76 USD`), split-leg arbitrage gap (`10.00 USD`), SARIF v2.1.0, CLI, Lean hygiene, and KURAL-3.
4. `docs/PR_SWITCHCONN_ALPESS_CORRIDOR_GATE.md`
   - This PR specification and verification matrix.

## 2. Measured Verification Matrix

| Scenario / Check | Metric | Verified Result |
|---|---|---|
| `K_4` canonical switch graph | Rainbow spanning trees / `VS_2` | `7` trees, `VS_2 = 4.009820`, `|I*| = 3 == r1 + r2` |
| Mixed graphic+partition cut | Nontrivial obstruction (`r1 > 0, r2 > 0`) | `|I*| = 3 == r1(A*) + r2(E-A*) < 4` |
| Marmara-Anatolia baseline (6 hubs, 5 switches) | Rainbow trees / 8-tree `VS_2` / Optimal USD | `48` trees, `VS_2 = 5.407602`, `626.50 km` / `644.98 USD` (`180.00 USD` cliff prevented) |
| Dual-edge fault (`C-GEB-DIL`, `C-ESK-ANK`) | Backup trees / `VS_2` / Optimal USD | `16` trees, `VS_2 = 3.935616`, `772.25 km` / `761.52 USD` (`+116.54 USD`, `50.25 km` leg = `42.76 USD`) |
| Switch outage (`SW5_ANKARA_TRUNK`) | Strong-duality obstruction + SARIF | `|I*| = 4 == r1(0) + r2(4) < 5`, `SWC001_RANK_OBSTRUCTION` |
| Lean 4.36.0 formalization | `SwitchConnGateMatroidRankSoundness.lean` | `exit_code = 0`, `stderr = ""`, 19/19 `#print axioms` standard |

## 3. Verification Commands

```bash
python3 -m unittest discover -s tests -p "test_switchconn_alpess_corridor_gate.py" -v
python3 -m proofgate.switchconn_alpess_corridor_gate --mode marmara --failed-switches SW5_ANKARA_TRUNK --format sarif
lean -DwarningAsError=true formal/SwitchConnGateMatroidRankSoundness.lean
```

## 4. Primary Sources

- Kern, Firbas, Sorge (2026), *Algorithms and Complexity of Connectivity Switching in Graphs* (LATIN 2026): https://arxiv.org/abs/2611.32927v1
- Friedman & Dieng (2023), *The Vendi Score: A Diversity Evaluation Metric for Machine Learning* (TMLR 2023): https://arxiv.org/abs/2210.02410
- OASIS SARIF Version 2.1.0 Specification: https://docs.oasis-open.org/sarif/sarif/v2.1.0/sarif-v2.1.0.html
