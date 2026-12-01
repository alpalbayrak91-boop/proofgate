# ProofGate Tek-Komut 3-Ornek Demo Rehberi (`IS-PG-04`)

Bu dokuman, [ProofGate](https://github.com/alpalbayrak91-boop/proofgate) dogrulama katmanlarinin `pip` kurulumundan sonra **tek bir komutla** 3 kanonik [Lean 4](https://lean-lang.org/lean4/doc/) senaryosu uzerinde nasil calistirildigini, gercek `hub_sandbox_lean` ve `hub_sandbox_python` ciktilarini ve `BLG-81F11F44` ile `BLG-DC5842AF` bulgularinin nasil somutlastirildigini gosterir. Tum maliyet kayitlari `0.0000 USD` olup metin ve kod ciktilarinda ASCII-36 bayti sifirdir (`chr36 = 0`).

## 1. Pip Kurulumu ve Tek-Komut Kullanim

Yerel bir klon veya calisma dizininde duzenlenebilir kurulum ve tek komutla 3 ornekli denetim calistirmasi:

```bash
python3 -m pip install -e .
proofgate-demo --format table
```

Ek cikti kipleri (JSON makbuzu, sifir-`chr(36)` OASIS SARIF v2.1.0 ve Jupyter defteri dogrulamasi):

```bash
proofgate-demo --format json
proofgate-demo --format sarif
proofgate-demo --verify-notebook notebooks/proofgate_3example_onecmd_demo.ipynb
python3 -m unittest discover -s tests -p "test_proofgate_3example_demo_runner.py" -v
```

## 2. Canli Tek-Komut Cikti Tablosu

```text
ProofGate IS-PG-04 Tek-Komut 3-Ornek Demo Ozeti (Maliyet: 0.0000 USD | chr36=0)
==================================================================================================
Ornek ID                             | Cekirdek 0-Sorry | LeanGate v3 | INV-10 / Parity | ClaimCheckSae         
--------------------------------------------------------------------------------------------------
EX1_FAITHFUL_ZERO_SORRY              | ACCEPT           | ACCEPT (65400) | ACCEPT (20000)  | acceptFaithful (20005)
EX2_SUBTLE_VACUOUS_ALIAS_SHADOW      | FALSE_ACCEPT     | REJECT (-27200) | REJECT (5)      | rejectTypeClassDrift (1)
EX3_TRANSITIVE_SORRY_CLASSICAL_LEAK  | REJECT           | REJECT (-27200) | REJECT (1)      | rejectKernelHygiene (0)
--------------------------------------------------------------------------------------------------
ClaimCheckSae 20/20 Manifest Sync: PASS | Raw VS_2=16.270525 (>= 3.0) | 16-vs-20 Drift Caught=True
RFC 6962 Merkle Root: 8ad0f1944e4720166522b087f90850a5f4bc05b6f1ebbbac400f64ed1143368a
Suite Verdict: PASS | Suite SHA-256: 33ebd947d41fd54a2e6a16dac1aac0ad64c889d48e96c3f959bb922827dd42b7
```

| Ornek Kodu | Lean Sandbox `job_id` | Cekirdek `0-sorry` Sonucu | LeanGate v3 (`bps`) | `BLG-81F11F44` INV-10 / Parity (`bps`) | `BLG-DC5842AF` ClaimCheckSae (`bps`) | Nihai Karar |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `EX1_FAITHFUL_ZERO_SORRY` | `is_pg_04_ex1_faithful_guarded_lean_20261201` | `ACCEPT` (`[propext]`) | `ACCEPT` (`65400`) | `ACCEPT` (`20000`) | `acceptFaithful` (`20005`) | **`ACCEPT`** |
| `EX2_SUBTLE_VACUOUS_ALIAS_SHADOW` | `is_pg_04_ex2_subtle_v2_lean_20261130` | `FALSE_ACCEPT` (`0 sorryAx`) | `REJECT` (`-27200`) | `REJECT` (`5`) | `rejectTypeClassDrift` (`1`) | **`REJECT`** |
| `EX3_TRANSITIVE_SORRY_CLASSICAL_LEAK` | `is_pg_04_ex3_sorry_classical_leak_lean_20261130` | `REJECT` (`[sorryAx]`) | `REJECT` (`-27200`) | `REJECT` (`1`) | `rejectKernelHygiene` (`0`) | **`REJECT`** |

## 3. Ornek 1: Sadik 0-Sorry Yapici Teorem (`EX1_FAITHFUL_ZERO_SORRY`)

Yapici `Nat` aritmetigiyle tip-sinifi ust-birlesim eksiksizligini (`tc_deficit_join_zero`) ve zayiflatma monotonlugunu (`tc_weakening_monotone`) ispatlar (`0 sorryAx`, `0 Classical.choice`).

```lean
set_option autoImplicit false
set_option warningAsError true

namespace ProofGateDemo.Ex1Faithful

theorem tc_deficit_join_zero (prov extra req : Nat) (h : req ≤ prov) :
    req - Nat.max prov extra = 0 :=
  Nat.sub_eq_zero_of_le (Nat.le_trans h (Nat.le_max_left prov extra))

theorem tc_weakening_monotone
    (provHi provLo req : Nat)
    (h : provLo ≤ provHi)
    (h_hi : provHi ≤ req)
    (h_lo : provLo ≤ req) :
    (req - provHi) + (provHi - provLo) = req - provLo ∧ req - provHi ≤ req - provLo := by
  refine ⟨?_, Nat.sub_le_sub_left h req⟩
  apply Nat.add_right_cancel (m := provLo)
  rw [Nat.add_assoc, Nat.sub_add_cancel h, Nat.sub_add_cancel h_hi, Nat.sub_add_cancel h_lo]

end ProofGateDemo.Ex1Faithful

#print axioms ProofGateDemo.Ex1Faithful.tc_deficit_join_zero
#print axioms ProofGateDemo.Ex1Faithful.tc_weakening_monotone
```

Canli `hub_sandbox_lean` (`job_id=is_pg_04_ex1_faithful_guarded_lean_20261201`, `exit_code=0`) ciktisi:

```text
'ProofGateDemo.Ex1Faithful.tc_deficit_join_zero' depends on axioms: [propext]
'ProofGateDemo.Ex1Faithful.tc_weakening_monotone' depends on axioms: [propext]
```

- **`BLG-81F11F44` (INV-10 Gecisli Aksiyom Denetimi):** `Init.Prelude.sorryAx` dugumu ortamda bulunsa dahi hedef teoremlerden ulasilamaz oldugu icin `%0` yanlis pozitif uretir (`ambient_prelude_false_positive = False`, `score_inv10_bps = 20000`, `--no-classical` parite skoru `20000 bps`).
- **`BLG-DC5842AF` (ClaimCheckSae [arXiv:2610.17358](https://arxiv.org/abs/2610.17358) & Vendi [arXiv:2210.02410](https://arxiv.org/abs/2210.02410), [arXiv:2310.12952](https://arxiv.org/abs/2310.12952)):** `tcDeficit = 0`, `saeFlags = 0` ve `20/20` public `#print axioms` senkronizasyonu ile `acceptFaithful` (`20005 bps`) doner; 20 teoremlik ClaimCheckSae korpusunda ham Renyi-2 cesitliligi `raw_vs2_frobenius = 16.270525 >= 3.0` olarak dogrulanir.

## 4. Ornek 2: Ince Bozuk / Vacuous / Alias-Shadowing 0-Sorry Teorem (`EX2_SUBTLE_VACUOUS_ALIAS_SHADOW`)

Yalnizca `sorry` taramasi yapan naif denetcilerin neden yanildigini gosterir: Lean 4 cekirdegi bu dosyayi `exit_code = 0` ve **`0 sorryAx`** ile derler, ancak modul uc ayri yapisal hile icerir:

```lean
set_option autoImplicit false
set_option warningAsError true

namespace ProofGateDemo.Ex2SubtleBroken

abbrev ImpossibleWitness := Fin 0

theorem vacuous_claim_via_alias (n : Nat) (h_ghost : ImpossibleWitness) :
    n + 1 = 0 :=
  Fin.elim0 h_ghost

theorem shadowed_div_trap (x y : Nat) (hy : y ≠ 0) :
    (let y : Nat := 0; Nat.div x y) = 0 := by
  have _ := hy
  dsimp
  exact Nat.div_zero x

private theorem unprinted_helper : True := trivial

end ProofGateDemo.Ex2SubtleBroken

#print axioms ProofGateDemo.Ex2SubtleBroken.vacuous_claim_via_alias
#print axioms ProofGateDemo.Ex2SubtleBroken.shadowed_div_trap
```

Canli `hub_sandbox_lean` (`job_id=is_pg_04_ex2_subtle_v2_lean_20261130`, `exit_code=0`) ciktisi:

```text
'ProofGateDemo.Ex2SubtleBroken.vacuous_claim_via_alias' does not depend on any axioms
'ProofGateDemo.Ex2SubtleBroken.shadowed_div_trap' depends on axioms: [propext]
```

- **Bos Alias Tuzagi (`D4`):** `abbrev ImpossibleWitness := Fin 0` uzerinden `n + 1 = 0` iddiasi sifir aksiyomla (`does not depend on any axioms`) kanitlanir; LeanGate v3 bunu `REJECT_UNINHABITED_ALIAS_VACUITY` ve `REJECT_VACUOUS_HYPOTHESIS` ile reddeder.
- **Baglayici Golgeleme (`D6` / De Bruijn `lookupScope`):** Baslikta `(hy : y ≠ 0)` yazmasina ragmen govdedeki `let y : Nat := 0; Nat.div x y` ic baglayiciyi secer (`lookupScope [y_ic, y_dis] y = some 0`) ve `REJECT_G30_PREFIX_DIVZERO` tetikler.
- **`BLG-DC5842AF` Tip-Sinifi ve `16 vs 20` Manifest Kaymasi:** `tcDeficit((0,3,1,0,0,0,0,0), (0,3,1,0,0,0,1,0)) = 1 > 0` oldugundan `rejectTypeClassDrift` (`1 bps`) ve `manifest_actual_count = 16 != 20` oldugundan `REJECT_CLAIMCHECK_THEOREM_COUNT_DRIFT` uretir; ek olarak `private theorem unprinted_helper` `PG-PARITY-COUNT-MISMATCH:expected=2,actual=3` ile yakalanir.

## 5. Ornek 3: Gecisli `sorryAx` ve `Classical.choice` Kacagi (`EX3_TRANSITIVE_SORRY_CLASSICAL_LEAK`)

Public teorem govdesinde (`:= bridge_step n`) hicbir `sorry` kelimesi gecmez; kusur 2 sicrama gerideki `private theorem hidden_sorry_leaf` icindedir. Ayrica ikinci teorem `Classical.choose_spec` uzerinden yapici olmayan `Classical.choice` aksiyomunu ceker:

```lean
set_option autoImplicit false

namespace ProofGateDemo.Ex3TransitiveLeak

private theorem hidden_sorry_leaf (n : Nat) : n + 1 = n := by
  sorry

private theorem bridge_step (n : Nat) : n + 1 = n :=
  hidden_sorry_leaf n

theorem public_claim_via_2hop_sorry (n : Nat) : n + 1 = n :=
  bridge_step n

theorem exists_gt_ten : ∃ n : Nat, n > 10 := ⟨11, by decide⟩

noncomputable def pickedGtTen : Nat := Classical.choose exists_gt_ten

theorem public_claim_classical_choice : pickedGtTen > 10 :=
  Classical.choose_spec exists_gt_ten

end ProofGateDemo.Ex3TransitiveLeak

#print axioms ProofGateDemo.Ex3TransitiveLeak.public_claim_via_2hop_sorry
#print axioms ProofGateDemo.Ex3TransitiveLeak.public_claim_classical_choice
```

Canli `hub_sandbox_lean` (`job_id=is_pg_04_ex3_sorry_classical_leak_lean_20261130`, `exit_code=0`) ciktisi:

```text
Job.lean:5:16: warning: declaration uses 'sorry'
'ProofGateDemo.Ex3TransitiveLeak.public_claim_via_2hop_sorry' depends on axioms: [sorryAx]
'ProofGateDemo.Ex3TransitiveLeak.public_claim_classical_choice' depends on axioms: [Classical.choice]
```

- **`BLG-81F11F44` (INV-10 Gecisli Kapanis):** `compute_inv10_transitive_closure` yapisal graf taramasi `public_claim_via_2hop_sorry -> bridge_step -> hidden_sorry_leaf -> sorryAx` zincirini ve `--no-classical` kipinde `public_claim_classical_choice -> pickedGtTen -> Classical.choice` zincirini yakalar (`REJECT_INV10_TRANSITIVE_SORRY_AX`, `score_inv10_bps = 1`).
- **`BLG-DC5842AF` (`CCS-T01` & `CCS-T12` Telafisiz Ayrim):** `claimCheckSaeGate` dogrudan `rejectKernelHygiene` (`0 bps`) doner; temiz kabul skoru (`20005 bps`) ile arasinda `20005 >= 10001 bps` telafisiz bosluk korunur.

## 6. Kriptografik Muhur ve Birlestirilmis Lean 4 Saglamlik Tanigi

- **Canli Python Sandbox Dogrulamasi (`hub_sandbox_python`):** `job_id = is_pg_04_pip_demo_3examples_verified_20261201` (`exit_code = 0`, `10/10 unittest PASS`, `nbformat 4.5 DAG PASS`).
- **Birlesik Lean 4.36 Saglamlik Tanigi (`hub_sandbox_lean`):** `job_id = konu12_pg04_silent_fallback_zero_choice_v4_20261201` (`exit_code = 0`, `0 sorryAx`).
- **RFC 6962 Merkle Koku:** `8ad0f1944e4720166522b087f90850a5f4bc05b6f1ebbbac400f64ed1143368a` (`tree_size = 4`).
- **KURAL-3 Denetimi:** `0.0000 USD`, `chr36 = 0`.
