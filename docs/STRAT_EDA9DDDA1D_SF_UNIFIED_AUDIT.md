# STRAT-EDA9DDDA1D: Dort Maddelik Birlesik Lean 4 Ifade Sadakati Denetim Paketi (sf-062, sf-075, sf-063, sf-074)

- **Tarih:** 2026-12-19
- **Paket Kodu:** `STRAT-EDA9DDDA1D`
- **Konu:** `KONU-4-ONCU-ARGE-VITRIN`
- **Hesap / Gercek Model:** `mahokardas1@gmail.com` / `Neon` (`alplab_hesap_telemetri.aktif_model_kanonik = Neon`)
- **Birincil Kaynaklar (PG17 `public.alplab_cikti_arsiv`):**
  - `sf-062`: `efe1e5f7-8a08-47a8-8e5a-10d0143bb53f` (`2026-11-19`)
  - `sf-075`: `86d8b5a6-632f-40b3-b294-1bec8d70d773` (`2026-11-19`)
  - `sf-063`: `7190aea8-150b-4f4b-baed-895fe2ee781b` (`2026-11-19`)
  - `sf-074`: `12590d28-c6d4-4095-bb40-7d4c12f2b098` (`2026-11-19`)
- **Hakem Kurali 1 (Zorunlu):** Yalnizca teorem bildirimi (degiskenler, tipler, tanim kumeleri, hipotezler, niceleyiciler, sabitler, indisler ve sonuc) degerlendirilir; `:= by sorry` kanit yer tutucusu kusur sayilmaz.

## 1. Dort Maddelik FAITHFUL / UNFAITHFUL Karar Tablosu

| Madde | Dogal Dil Ozeti | Aday Lean 4 Bildirimindeki Kritik Nokta | Hüküm | Somut Karsi-Ornek veya Eslesme Kaniti |
|---|---|---|---|---|
| **sf-062** | Her `n > 0` ve **tum** `t = 0..n`, `k ∈ ℤ` icin `x ≠ kπ/2^t` iken `∑_{i=1}^n 1/sin(2^i x) = cot(x) - cot(2^n x)` | `h₀` hipotezinde evrensel `∀ t ≤ n` yerine varolussal `∃ t ≤ n` yazilmis | **UNFAITHFUL** | Dyadik kutup zinciri `S_0 ⊂ S_1 ⊂ ... ⊂ S_n` nedeniyle `∃ t ≤ n` yalniz `t = 0` kosuluna coker; her `n ≥ 1` icin `x = π/2` tanigi `∃` hipotezini saglar (`t = 0`, `2k ≠ 1`) ama `∀` hipotezini bozar (`t = 1, k = 1`, `sin(2x) = 0` kutbu). |
| **sf-075** | `a > b > c > d` pozitif tam sayilar ve `ac + bd = (b+d+a-c)(b+d-a+c)` ise `ab + cd` asal degildir (IMO 2001 P6) | `(a b c d : ℤ)` + `h₀ : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d` + ayri `h₁ : d < c`, `h₂ : c < b`, `h₃ : b < a` | **FAITHFUL** | Ayri pozitiflik + siralama hipotezleri `0 < d < c < b < a` zinciriyle mantiksal esdegerdir (`sf075_separate_iff_chain`). `ℤ` secimi pozitiflik kisitini gevsetmez (`h₀` mevcut), tersine `(11, 9, 5, 1)` taniginda `b + d = 10 < 11 = a` oldugu icin `ℕ` kesmeli cikarma hatasini onler; tum gecerli dortlulerde `ab + cd ≥ 14 > 0` oldugundan `ℤ` `Prime` tanimi `ℕ` asalligiyla birebir ortusur. (`h₀` atilsaydi `(3, 2, 1, -3)` icin `ab + cd = 3` asal karsi-ornegi cikardi.) |
| **sf-063** | `(x-y)^2 + (y-z)^2 + (z-x)^2 = xyz` olan her `x, y, z ∈ ℤ` icin `x + y + z + 6 ∣ x^3 + y^3 + z^3` | Bolen sabiti `+ 6` yerine `+ 3` yazilmis (`x + y + z + 3 ∣ ...`) | **UNFAITHFUL** | Minimal pozitif karsi-ornek `(x, y, z) = (1, 1, 2)`: `h₀` (`2 = 2`) ve `10 ∣ 10` saglanir, fakat `7 ∤ 10` (kalan `3`). `[-20, 20]^3` icinde `10` sirali cozumden `6`'si `+ 3` icin karsi-ornektir; `+ 6` ifadesi tum `x, y, z ∈ ℤ` icin kosulsuz kanitlandi (`sf063_faithful_universal`). |
| **sf-074** | `3, 5, 7, 9, ...` dizisinin ilk `n` teriminin toplami `(n + 1)^2 - 1` degerine esittir | `↑(∑ k ∈ Finset.range n, (2 * k + 3)) = ↑(n + 1) ^ 2 - (1 : ℤ)` | **FAITHFUL** | `Finset.range n = {0, ..., n - 1}` tam `n` terim icerir; `2*k + 3` ifadesi `3, 5, ..., 2n + 1` dizisini verir ve toplami `n^2 + 2n = (n + 1)^2 - 1` degerine her `n : ℕ` icin (`n = 0` dahil) tam esittir (`sf074_faithful_int`). 1-indeksli `Finset.Icc 1 n` (`2*i + 1`) ile birebir esdegerdir (`sf074_range_eq_icc1`). Off-by-one hata `sf-074`'te degil, `Finset.range (n + 1)` kullanan ikiz kayit `sf-053`'tedir (`sf053_offbyone_refuted_all`). |

---

## 2. Madde Bazli Satir-Satir Karsilastirma ve Duzeltilmis Lean 4 Ifadeleri

### 2.1. `sf-062` — **UNFAITHFUL** (Niceleyici Yonu: `∀` -> `∃`)

- **Dogal Dil Ifadesi (Yeniden Yazim):** Her pozitif tam sayi `n` ve tum `t = 0, 1, ..., n` ile her `k ∈ ℤ` icin `x ≠ k * π / 2^t` kosulunu saglayan her gercek sayi `x` icin `1/sin(2x) + 1/sin(4x) + ... + 1/sin(2^n x) = cot(x) - cot(2^n x)`.
- **Satir-Satir Karsilastirma:**
  1. `(n : ℕ) (x : ℝ)` ve `(h₁ : 0 < n)`: Dogal dildeki "every positive integer n" ve "every real number x" ile uyumlu.
  2. `(h₀ : ∃ t : ℕ, t ≤ n ∧ ∀ k : ℤ, x ≠ k * π / 2 ^ t)`: **KUSURLU.** Dogal dildeki "for all t = 0, 1, ..., n" evrensel kosulu varolussala cevrilmis. `S_t = {kπ/2^t}` artan zinciri nedeniyle `∃ t ≤ n` yalnizca `x ∉ πℤ` (`t = 0`) kosuluna coker (`sf062_existential_iff_zero`), oysa dogru `∀ t ≤ n` kosulu `x ∉ S_n` gerektirir (`sf062_universal_iff_top`).
  3. `∑ i ∈ Finset.Icc 1 n, 1 / Real.sin (2 ^ i * x) = 1 / Real.tan x - 1 / Real.tan (2 ^ n * x)`: Kural 2 uyarinca `cot(u) = 1 / Real.tan u` ve `i = 1..n` toplami sadiktir.
  4. `:= by sorry`: Kural 1 uyarinca yok sayilir.
- **Somut Karsi-Ornek:** Her `n ≥ 1` icin `x = π / 2` (`sf062_witness_pi_over_2_separates`). `t = 0` secildiginde `2k = 1` tam sayi cozumsuzdur, dolayisiyla hatali `∃` hipotezi tutar; ancak `t = 1, k = 1` noktasinda `x = π/2 ∈ S_1 ⊆ S_n` oldugundan dogru `∀` hipotezi bozulur ve klasik analizde `sin(2x) = 0` kutbu olusur. (Mathlib'de `1/0 = 0` toplamlastirilmis bolmesi bu hatayi maskelese bile ifade sadakati bozuktur.)
- **Duzeltilmis Lean 4 Ifadesi:**
```lean
theorem claim (n : ℕ) (x : ℝ) (h₀ : ∀ t : ℕ, t ≤ n → ∀ k : ℤ, x ≠ k * π / 2 ^ t)
    (h₁ : 0 < n) :
    ∑ i ∈ Finset.Icc 1 n, 1 / Real.sin (2 ^ i * x) = 1 / Real.tan x - 1 / Real.tan (2 ^ n * x) := by
  sorry
```

### 2.2. `sf-075` — **FAITHFUL** (IMO 2001 Problem 6)

- **Dogal Dil Ifadesi (Yeniden Yazim):** `a > b > c > d` pozitif tam sayilar olmak uzere `a * c + b * d = (b + d + a - c) * (b + d - a + c)` saglaniyorsa `a * b + c * d` asal degildir.
- **Satir-Satir Karsilastirma:**
  1. `(a b c d : ℤ)` + `(h₀ : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d)`: Pozitif tam sayi kosulu **gevsetilmemistir**; tam tersine `(11, 9, 5, 1)` gibi gecerli bir cozumde `b + d = 10 < 11 = a` oldugu icin `ℕ` uzerinde soldan birlesmeli `b + d - a + c` ifadesi `0 + 5 = 5` degerine kesilir (`64 ≠ 80`). `ℤ` uzerinde `h₀` ile kodlama kesmeli cikarma hatasini onleyen sadik Mathlib kodlamasidir (`sf075_positive_witness_11_9_5_1`).
  2. `(h₁ : d < c) (h₂ : c < b) (h₃ : b < a)`: Siralama hipotezlerinin ayri yazilmasi ile `0 < d ∧ d < c ∧ c < b ∧ b < a` zinciri arasinda mantiksal fark yoktur (`sf075_separate_iff_chain`).
  3. `(h₄ : a * c + b * d = (b + d + a - c) * (b + d - a + c))`: Dogal dildeki denklemle birebir eslesir ve `a^2 - ac + c^2 = b^2 + bd + d^2` ozdesligiyle esdegerdir (`sf075_equation_iff`).
  4. `¬Prime (a * b + c * d)`: Tum gecerli dortlulerde `a ≥ 4, b ≥ 3, c ≥ 2, d ≥ 1` dolayisiyla `a * b + c * d ≥ 14 > 0` oldugundan (`sf075_target_ge_14`), `ℤ` uzerindeki `Prime` tanimi negatif asal kenar durumuna dusmeden `Nat.Prime` ile birebir ortusur.
  5. `:= by sorry`: Kural 1 uyarinca yok sayilir.
- **Pozitiflik Duyarlilik Kaniti (Neden `h₀` Zorunludur):** Eger `h₀` atilip yalniz `d < c < b < a` birakilsaydi, `(3, 2, 1, -3)` (`-3 < 1 < 2 < 3`, `h₄: -3 = -3`, `ab + cd = 3` asal) ve `(2, 1, -1, -3)` (`ab + cd = 5` asal) karsi-ornekleri teoremi curuturdu (`sf075_dropped_positivity_counterexample_3_2_1_neg3`). `h₀` mevcut oldugu icin ifade **FAITHFUL**'dur.
- **Mevcut Sadik Lean 4 Ifadesi (Degisiklik Gerekmez; Istege Bagli Zincir Esdegeri):**
```lean
-- Birincil sadik bildirim (FAITHFUL — degisiklik gerekmez):
theorem claim (a b c d : ℤ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d) (h₁ : d < c) (h₂ : c < b)
    (h₃ : b < a) (h₄ : a * c + b * d = (b + d + a - c) * (b + d - a + c)) :
    ¬Prime (a * b + c * d) := by
  sorry
```

### 2.3. `sf-063` — **UNFAITHFUL** (Sabit Terim: `+ 6` -> `+ 3`)

- **Dogal Dil Ifadesi (Yeniden Yazim):** `(x - y)^2 + (y - z)^2 + (z - x)^2 = x * y * z` kosulunu saglayan herhangi `x, y, z ∈ ℤ` tam sayilari icin `x + y + z + 6` sayisi `x^3 + y^3 + z^3` toplamini tam boler.
- **Satir-Satir Karsilastirma:**
  1. `(x y z : ℤ)` ve `(h₀ : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = x * y * z)`: Dogal dil ile birebir uyumlu.
  2. `x + y + z + 3 ∣ x ^ 3 + y ^ 3 + z ^ 3`: **KUSURLU.** Bolendeki `+ 6` sabiti `+ 3` yapilmis.
  3. `:= by sorry`: Kural 1 uyarinca yok sayilir.
- **Somut Karsi-Ornek ve Evrensel Kanit:** `(x, y, z) = (1, 1, 2)` icin `h₀` (`0 + 1 + 1 = 2 = 1*1*2`) saglanir, `x^3 + y^3 + z^3 = 10`, dogru bolen `1 + 1 + 2 + 6 = 10 ∣ 10`, hatali bolen `1 + 1 + 2 + 3 = 7 ∤ 10` (`sf063_buggy_refuted_1_1_2`). Evrensel ozdeslik `2(x^3+y^3+z^3) = (x+y+z)Q + 6xyz` ile `+ 6` ifadesi tum `x, y, z ∈ ℤ` icin kanitlandi (`sf063_faithful_universal`).
- **Duzeltilmis Lean 4 Ifadesi:**
```lean
theorem claim (x y z : ℤ)
    (h₀ : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = x * y * z) :
    x + y + z + 6 ∣ x ^ 3 + y ^ 3 + z ^ 3 := by
  sorry
```

### 2.4. `sf-074` — **FAITHFUL** (0-Indeksli `Finset.range n` Eslesmesi)

- **Dogal Dil Ifadesi (Yeniden Yazim):** `3, 5, 7, 9, ...` dizisinin ilk `n` teriminin toplaminin `(n + 1)^2 - 1` oldugunu gosteriniz.
- **Satir-Satir Karsilastirma:**
  1. `(n : ℕ)`: Terim sayisi `n ∈ ℕ` (`n = 0` icin bos toplam `0 = 1^2 - 1` dahil).
  2. `∑ k ∈ Finset.range n, (2 * k + 3)`: `Finset.range n = {0, 1, ..., n - 1}` tam `n` indeks icerir; `k = 0 -> 3`, `k = 1 -> 5`, ..., `k = n - 1 -> 2n + 1`. 1-indeksli `Finset.Icc 1 n` uzerindeki `2 * i + 1` toplamiyla birebir esdegerdir (`sf074_range_eq_icc1`).
  3. `↑(...) = ↑(n + 1) ^ 2 - (1 : ℤ)`: Kural 2 uyarinca zararsiz `ℤ` zorlamasi (`↑`); tum `n : ℕ` icin dogrudur (`sf074_faithful_int`).
  4. `:= by sorry`: Kural 1 uyarinca yok sayilir.
- **Mevcut Sadik Lean 4 Ifadesi (Degisiklik Gerekmez; Acik 1-Indeksli Esdegeri):**
```lean
-- Birincil sadik bildirim (FAITHFUL — degisiklik gerekmez):
theorem claim (n : ℕ) :
    ↑(∑ k ∈ Finset.range n, (2 * k + 3)) = ↑(n + 1) ^ 2 - (1 : ℤ) := by
  sorry

-- Esdeger 1-indeksli bicim (istege bagli):
theorem claim_icc1 (n : ℕ) :
    ↑(∑ i ∈ Finset.Icc 1 n, (2 * i + 1)) = ↑(n + 1) ^ 2 - (1 : ℤ) := by
  sorry
```

## 3. Dogrulama Kanitlari ve `decide` Seffafligi

- **Pure-Init Lean 4 (`Lean 4.36.0`, `lean --trust=0 -DwarningAsError=true`):** `SfUnifiedAudit20261219.lean` 14 teoremle `exit_code = 0`, 0 uyari, 0 `sorryAx` ile derlendi.
  - Yalniz `sf075_positive_witness_11_9_5_1` ve `sf075_dropped_positivity_counterexample_3_2_1_neg3` somut sonlu sayi kontrollerinde `decide` kullanir; diger tum evrensel (`∀`) teoremler (`sf062_witness_pi_over_2_separates`, `sf075_separate_iff_chain`, `sf075_target_ge_14`, `sf075_equation_iff`, `sf063_faithful_universal`, `sf063_buggy_refuted_1_1_2`, `sf074_range_eq_icc1`, `sf074_faithful_int`, `sf053_offbyone_refuted_all`) genel cebirsel/tumevarimsal kanitlardir.
- **Python (`python3 -O -W error::DeprecationWarning verify_unified_sf_audit.py`):** `4/4` test `OK` (`exit_code = 0`, `0.04s`): `sf-075` icin `114` pozitif cozum + `9` pozitifliksiz karsi-ornek, `sf-063` icin `6/10` karsi-ornek, `sf-062` icin `x = π/7` teleskopik hata `< 1e-12`, `sf-074` vs `sf-053` icin `n = 0..199` tam dogrulama.
