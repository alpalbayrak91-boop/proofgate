# ProofGate Pre-Proof v2.2 — `finite_orbit_exhaustion` Kabul Paketi

Bu paket, U205'in PR #153 sonrası v2.2 entegrasyonunda doğrudan tüketebilmesi için genel kapı çekirdeği ile Erdős #643 `c0_a00 (2,0,0)` örnek/fixture katmanını birbirinden ayırır. `proofgate` `main` dalına ve `US5/precheck_v2.py` dosyasına dokunulmamıştır.

## Paket Düzeni

### 1. Genel Çekirdek (Alan-Bağımsız, U205 Tüketimine Hazır)
- `orbit_exhaustion_gate.py`: Genel `verify_orbit_exhaustion_receipt(...)`, `verify_drat_lrat_completeness_certificate(...)`, stdlib şema doğrulayıcısı ve tek-komut CLI (`validate-schema`, `verify`). Sıfır `assert`, stdlib-only (`python3 -O -IB -W error` güvenli).
- `orbit_exhaustion_receipt.schema.json`: `finite_orbit_exhaustion` makbuzu için JSON Schema (Draft 2020-12).

### 2. Örnek / Fixture Katmanı (Erdős #643 `c0_a00 (2,0,0)`)
- `fixtures/e643_c0_a00_adapter.py`: `c0_a00 (2,0,0)` adaptörü (`build_domain_adapter()`) ve 8 hücreli kabul koşucusu.
- `fixtures/e643_c0_a00_ref05_receipt.json`: Canlı doğrulanan 1.474-yörüngeli (`37.179` etiketli graf) `REF-05` makbuzu (`semantic_encoding_verified=false`, `qed_accept_allowed=false`).
- `fixtures/artifact_manifest.json`: Çok-megabaytlık CNF/DRAT/LRAT dosyalarını depoya kopyalamadan yol + SHA-256 + boyut + çıkış kodu manifesti.
- `fixtures/independent_dimacs_semantic_checker.py` (Tur 6): Mevcut adaptörden ve kapıdan sıfır import alan, ham DIMACS'ı doğrudan okuyup `37.179` geçerli 18-kenar maskının tamamı için Sinz yardımcı değişkenlerini kuran bağımsız model & yapısal cümle denetçisi.
- `fixtures/e643_c0_a00_semantic_sidecar.json` (Tur 6): `PENDING_US2_REVIEW` durumundaki sidecar sertifikası (`semantic_encoding_verified=false`, `qed_accept_allowed=false`). US2 bağımsız hakem onayı gelmeden `semantic_encoding_verified=true` yapılmaz.

## Güven Sınırı (Zorunlu Sözleşme)

- **DRAT/LRAT neyi kanıtlar?** `drat-trim -L` doğrulaması yalnızca `cnf_sha256` ile bağlı DIMACS CNF formülünün **UNSAT** olduğunu kanıtlar.
- **DRAT/LRAT neyi kanıtlamaz?** Verilen CNF'nin domain'in *"eksik bir geçerli yörünge vardır"* sorgusunu **sadık (faithfully)** kodladığını kanıtlamaz.
- **Kapanış kuralı:** Bağımsız semantik kodlama doğrulaması (`semantic_encoding_verified = true`, hakem onaylı) olmadığı sürece `qed_accept_allowed = false` zorunludur ve doğrulama kapsamı açık olarak raporlanır.

## 8 Hücreli Kabul Matrisi ve Çalıştırma Etiketleri

| Hücre | Etiket | Gereken İkili | Beklenen Karar | Çıkış Kodu |
|---|---|---|---|---:|
| `ATK-21` | `offline_stdlib` | Yok | `REJECTED` | `2` |
| `ATK-22` | `offline_stdlib` | Yok | `REJECTED` | `2` |
| `ATK-23` | `offline_stdlib` | Yok | `REJECTED` | `2` |
| `ATK-24` | `offline_stdlib` | Yok | `UNVERIFIABLE_LOCAL_DATA` (fail-closed) | `2` |
| `ATK-25` | `offline_stdlib` | Yok | `REJECTED` | `2` |
| `REF-04` | `offline_stdlib` | Yok | `VERIFIED` (`qed_accept_allowed=false`) | `0` |
| `ATK-25b` | `live_binary_required` | `drat-trim` | `REJECTED` (`drat-trim rc=1`) | `2` |
| `REF-05` | `live_binary_required` | `kissat` + `drat-trim` | `VERIFIED` (`drat-trim -L rc=0`, `s VERIFIED`, `qed_accept_allowed=false`) | `0` |

## Tek-Komut CLI Örnekleri

```bash
# 1. Makbuz şema denetimi (çevrimdışı)
python3 -O -IB -W error orbit_exhaustion_gate.py validate-schema \
  --receipt fixtures/e643_c0_a00_ref05_receipt.json

# 2. Bağımsız replay ile doğrulama (çevrimdışı)
python3 -O -IB -W error orbit_exhaustion_gate.py verify \
  --receipt fixtures/e643_c0_a00_ref05_receipt.json \
  --adapter fixtures/e643_c0_a00_adapter.py \
  --replay-from-adapter

# 3. Canlı drat-trim -L sertifika doğrulaması (CNF + DRAT dosyalarıyla)
python3 -O -IB -W error orbit_exhaustion_gate.py verify \
  --receipt fixtures/e643_c0_a00_ref05_receipt.json \
  --adapter fixtures/e643_c0_a00_adapter.py \
  --cnf /tmp/cnf_1474.cnf --proof /tmp/cnf_1474.drat
```

## Verifier & Scope Contract (v2.2 Hardened)

- `format="drat"` requires `verifier_cmd` in `{"drat-trim", "drat-trim -L"}`; `format="lrat"` requires `verifier_cmd` in `{"lrat-check", "cake_lpr"}` (`drat-trim -L` emits LRAT and does not verify `.lrat` inputs).
- `certificate_scope` is required (`exhaustive_missing_orbit` or `per_leaf_partial`). Under `coverage_mode="exhaustive"`, `certificate_scope="exhaustive_missing_orbit"` and adapter `build_missing_orbit_cnf_fn` hash binding are mandatory before any subprocess runs.
- `pr86_s11_ext_ge11_partial_lrat_receipt.json` provides a real `per_leaf_partial` (`BNB_COMPLETE_PARTIAL_LRAT`, `14/296,463` LRAT leaves) reference fixture.
