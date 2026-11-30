# ProofGate v2.1.0 GitHub Marketplace Yayin & KONU-5 CI Kota Kontrol Listesi

Bu kontrol listesi, `alpalbayrak91-boop/proofgate` deposunun **ProofGate Omni-Gate Action v2.1.0** surumu olarak GitHub Marketplace uzerinde yayinlanmasi ve CI/CD kota/hibe kapilarinin dogrulanmasi icin teknik ve guvenlik adimlarini tanimlar.

## 1. `action.yml` ve Konteyner Sozlesmesi (GitHub Marketplace Uyumu)
- [x] `name` (`ProofGate Omni-Gate Action`), `author` (`Alp Albayrak`) ve `branding` (`icon: shield`, `color: green`) tanimli.
- [x] `description` uzunlugu `113` karakter (`<= 125` karakter GitHub Marketplace ust sinirina tam uyumlu).
- [x] `inputs.mode` listesi `proofgate/action_runner.py` icindeki `ALLOWED_ACTION_MODES` ile birebir eslesir (`check-inv10`, `check-ci-quota`, `merkle-root`, `slsa-attest` dahil `21` kip).
- [x] `outputs` (`verdict`, `primary_code`, `sarif_path`, `merkle_root`, `receipt_sha256`) tanimli ve CWE-93 satir-sonu enjeksiyonuna karsi temizlenerek `GITHUB_OUTPUT` dosyasina yazilir.
- [x] `runs.using: docker` ve kok `Dockerfile` (`ENTRYPOINT ["python3", "-m", "proofgate.action_runner"]`) uyumlu.

## 2. Guvenlik, Formal Dogrulama ve KONU-5 Kota/Maliyet Kapisi
- [x] **INV-10 Gecisli Aksiyom Kapisi:** `proofgate/inv10_transitive_axiom_gate.py` standart disi (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, ozel aksiyomlar) gecisli bagimliliklari fail-closed reddeder.
- [x] **KONU-5 CI/CD Kota & Ekosistem Kapisi (`check-ci-quota`):** `proofgate/ci_quota_marketplace_radar.py` 2026 GitHub Actions SKU tarifelerini (`actions_linux_slim` `0.0020 USD/dk`, `actions_linux_arm` `0.0050 USD/dk`, `actions_linux` `0.0060 USD/dk`, `actions_windows` `0.0100 USD/dk`, `actions_macos` `0.0620 USD/dk`; acik depolarda standart kosucular `0.0000 USD/dk`), tam-dakika yukari yuvarlama kaybini (`ceil(s/60)`), Bayesyen Gamma-Poisson/Negatif-Binom asim olasiligini ve 5 ekosistem hibe/kredi kapisini denetler.
- [x] **Lean 4.36+ `--trust=0 -DwarningAsError=true` (0 sorry, 0 Classical.choice):** `formal/ProofGateInv10TransitiveAxiomV21Soundness.lean` (`13` teorem) ve `formal/Konu5ProofGateV210QuotaSoundness.lean` (`18` teorem) sifir `sorryAx` ve sifir `Classical.choice` ile derlendi.
- [x] **KURAL-3 (0 chr(36) / USD):** Kaynak kod, Lean dosyalari, is akislari, SARIF ciktilari ve dokumanlarda `0` adet literal `chr(36)` bayti bulunur; parasal tutarlar yalnizca `USD` ile yazilir.

## 3. Deterministik Dagitim Paketi (`dist/proofgate-v2.1.0-action.zip`)
- [x] `scripts/build_action_dist.py` sabit ZIP zaman damgasi (`1980-01-01 00:00:00`), `git ls-files` tabanli izlenen dosya hijyeni ve sabit POSIX `0644` izinleri ile bit-esit `dist/proofgate-v2.1.0-action.zip` ve `.sha256` dosyasini uretir.

## 4. GitHub Release & Marketplace Son Yayin Adimlari (Yetkili Hesap)
1. `feat/0ab375cd-bd1a-4b28-963e-596db421b42d` / `feat/FLEX-202611291332-09FD96` dalindan `main` dalina PR acip yesil CI sonrasinda birlestirin.
2. GitHub Releases uzerinde `v2.1.0` surumunu duzenleyip (`Edit release`) **"Publish this Action to the GitHub Marketplace"** kutusunu isaretleyin (2FA ve GitHub Marketplace Developer Agreement kabulu gerekir; Birincil kategori: **Code quality**, Ikincil kategori: **Security**).
3. `funding.json` v1.1.0 (`25000.00 USD` FLOSS/fund) yaninda GitHub Sponsors profilini etkinlestirerek `10000.00 USD` GitHub Secure Open Source Fund basvuru kapisini acin.
