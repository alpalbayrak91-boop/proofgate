-- SPDX-License-Identifier: MIT
/-!
# EKSIK_ATAMA Minimal Yeniden Uretim ve Duzeltme Dogrulamasi
Paket: STRAT-D33DC65B6D | Konu: KONU-4-ONCU-ARGE-VITRIN

Denklem derleyicisi kalip esleme (`| kalip => govde`) bicimindeki bildirimler
ust-seviye `:=` atama jetonu tasimaz. Eski yalniz-`:=` arayan KAPI-1 cozumleyicisi
bu gecerli Lean 4.36.0 bildirimlerinde yanlis-pozitif `EKSIK_ATAMA:sag_sifir_toplam`
hatasi verirken, duzeltilmis cozumleyici ve Lean 4.36.0 cekirdegi sifir aksiyomla dogrular.
-/

namespace AlpLab.KalipEslemeMinimal

theorem sag_sifir_toplam : ∀ n : Nat, n + 0 = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (sag_sifir_toplam n)

def cift_mi : Nat → Bool
  | 0 => Bool.true
  | 1 => Bool.false
  | n + 2 => cift_mi n

theorem cift_iki_kati : ∀ k : Nat, cift_mi (2 * k) = Bool.true
  | 0 => rfl
  | k + 1 => by
    have h : 2 * (k + 1) = 2 * k + 2 := Nat.mul_succ 2 k
    rw [h]
    exact cift_iki_kati k

end AlpLab.KalipEslemeMinimal
