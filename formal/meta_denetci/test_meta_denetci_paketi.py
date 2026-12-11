#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""
STRAT-D33DC65B6D Birim ve Canli Cekirdek Entegrasyon Test Paketi.
`python3 -B -O -W error -m unittest` altinda assert-bagimsiz (self.assert*) calisir.
"""

from __future__ import annotations

import json
from pathlib import Path
import sys
import unittest

PAKET_DIZINI = Path(__file__).resolve().parent
if str(PAKET_DIZINI) not in sys.path:
    sys.path.insert(0, str(PAKET_DIZINI))

import meta_denetci_paketi as mdp  # noqa: E402


class MetaDenetciKapi1CanliTest(unittest.TestCase):
    def test_01_yorum_dizge_ve_karakter_sabiti_temizleyici(self) -> None:
        kaynak = (
            "theorem t1 (h' : Char = Char) : Char = Char := by\n"
            "  /- dis yorum /- ic yorum sorry \"tirnak\" -/ don't 'x' -/\n"
            "  have c : Char := '\"' -- satir sonunda axiom ve native_decide\n"
            "  have s : String := \"icinde sorryAx ve local notation var\"\n"
            "  exact h'\n"
        )
        temiz, hata = mdp.sozcuksel_arindir(kaynak)
        self.assertIsNone(hata)
        self.assertIsNotNone(temiz)
        temiz_metin = temiz or ""
        self.assertEqual(temiz_metin.count("\n"), kaynak.count("\n"))
        jetonlar = mdp.jetonlastir(temiz_metin)
        self.assertIn("h'", jetonlar)
        for yasak in ("sorry", "sorryAx", "axiom", "native_decide", "notation"):
            self.assertNotIn(yasak, jetonlar)

    def test_02_acik_yorum_fazla_kapanis_ve_acik_dizge_reddi(self) -> None:
        _, h1 = mdp.sozcuksel_arindir("theorem t : True := /- acik /- ic -/")
        self.assertEqual(h1, "ACIK_KALAN_BLOK_YORUMU")
        _, h2 = mdp.sozcuksel_arindir("theorem t : True := trivial -/")
        self.assertEqual(h2, "FAZLA_BLOK_YORUM_KAPANISI")
        _, h3 = mdp.sozcuksel_arindir('def s : String := "kapanmayan')
        self.assertEqual(h3, "ACIK_KALAN_DIZGE")

    def test_03_eksik_atama_minimal_yeniden_uretim_ve_duzeltme(self) -> None:
        dosya = PAKET_DIZINI / "EKSIK_ATAMA_minimal_yeniden_uretim.lean"
        kaynak = dosya.read_text(encoding="utf-8")
        eski = mdp.yapisal_cozumle_eski_hatali(kaynak)
        self.assertFalse(eski.gecerli)
        self.assertEqual(eski.hata_kodu, "EKSIK_ATAMA:sag_sifir_toplam")

        yeni = mdp.yapisal_cozumle(kaynak)
        self.assertTrue(yeni.gecerli)
        self.assertIsNone(yeni.hata_kodu)
        self.assertEqual(
            [tb.tam_ad for tb in yeni.teoremler],
            [
                "AlpLab.KalipEslemeMinimal.sag_sifir_toplam",
                "AlpLab.KalipEslemeMinimal.cift_iki_kati",
            ],
        )
        self.assertTrue(all(tb.govde_bicimi == "kalip_esleme" for tb in yeni.tum_bildirimler))

        gercek_eksik = "theorem govdesiz (n : Nat) : n = n\n"
        bozuk = mdp.yapisal_cozumle(gercek_eksik)
        self.assertFalse(bozuk.gecerli)
        self.assertEqual(bozuk.hata_kodu, "EKSIK_ATAMA:govdesiz")

    def test_04_ce_md_1_2_3_karsi_ornek_kapatimlari(self) -> None:
        modul = "AlpLab.Sertlestirme"
        kanonik = "theorem t_bir (n : Nat) : n + 0 = n := by sorry\n"
        aday = "theorem t_bir (n : Nat) : n + 0 = n := Nat.add_zero n\n"
        aks = {"t_bir": []}
        graf = {modul: []}
        gecerli_sha = mdp.sha256_metin(aday)

        oz_bos_kaynak = mdp.aday_icin_ozet_uret(
            modul, kanonik, ("t_bir",), aday, aks, graf, ("", ""), gecerli_sha
        )
        s_ce1 = mdp.meta_denetle(
            modul, kanonik, aday, ("t_bir",), aks, graf, oz_bos_kaynak, ("", ""), gecerli_sha
        )
        self.assertEqual(s_ce1.basarisiz_degismezler, ("INV-02",))

        buyuk_sha = gecerli_sha.upper()
        oz_buyuk = mdp.aday_icin_ozet_uret(
            modul, kanonik, ("t_bir",), aday, aks, graf, ("aday.lean",), buyuk_sha
        )
        s_ce2_ok = mdp.meta_denetle(
            modul, kanonik, aday, ("t_bir",), aks, graf, oz_buyuk.upper(), ("aday.lean",), buyuk_sha
        )
        self.assertTrue(s_ce2_ok.kapi2_gecti)

        s_ce2_bos = mdp.meta_denetle(
            modul, kanonik, aday, ("t_bir",), aks, graf, oz_buyuk, ("aday.lean",), ""
        )
        self.assertIn("INV-07", s_ce2_bos.basarisiz_degismezler)

        para_karakteri = chr(36)
        aday_para = aday + f"-- tutar {para_karakteri}500 olarak yazildi\n"
        sha_para = mdp.sha256_metin(aday_para)
        oz_para = mdp.aday_icin_ozet_uret(
            modul, kanonik, ("t_bir",), aday_para, aks, graf, ("aday.lean",), sha_para
        )
        s_ce3 = mdp.meta_denetle(
            modul, kanonik, aday_para, ("t_bir",), aks, graf, oz_para, ("aday.lean",), sha_para
        )
        self.assertEqual(s_ce3.basarisiz_degismezler, ("INV-06",))

    def test_05_dort_kapili_oz_degisim_terfi_8x8_ve_atomik_geri_alma(self) -> None:
        modul = "AlpLab.Aritmetik"
        kanonik = (
            "theorem add_zero_sag (n : Nat) : n + 0 = n := by sorry\n"
            "theorem zero_add_sol (n : Nat) : 0 + n = n := by sorry\n"
        )
        graf = {modul: []}
        k_ilk = "theorem add_zero_sag (n : Nat) : n + 0 = n := Nat.add_zero n\n"
        durum0 = mdp.MevcutDurum(
            modul_adi=modul,
            kanonik_kaynak=kanonik,
            mevcut_kaynak=k_ilk,
            kaynak_dosyalar=("aritmetik.lean",),
            dogrulanan_teoremler=frozenset({"add_zero_sag"}),
            bagimlilik_grafi=graf,
        )

        k_terfi_uyumlu = (
            "/- ic ice /- yorumda sorry -/ temizlenir -/\n"
            "theorem add_zero_sag (n : Nat) : n + 0 = n := Nat.add_zero n\n"
            "theorem zero_add_sol (n : Nat) : 0 + n = n := Nat.zero_add n\n"
        )
        hedefler = ("add_zero_sag", "zero_add_sol")
        aks = {"add_zero_sag": [], "zero_add_sol": ["propext"]}
        sha1 = mdp.sha256_metin(k_terfi_uyumlu)
        oz1 = mdp.aday_icin_ozet_uret(
            modul, kanonik, hedefler, k_terfi_uyumlu, aks, graf, ("aritmetik.lean",), sha1
        )
        yama1 = mdp.AdayYama(k_terfi_uyumlu, ("aritmetik.lean",), sha1, hedefler, aks, graf, oz1)
        karar1, durum1, rapor1 = mdp.dort_kapili_oz_degisim(durum0, yama1)
        self.assertEqual(karar1, "TERFI_ONAYLANDI")
        self.assertEqual(rapor1["karsit_model_ozeti"], "8/8")
        self.assertTrue(rapor1["ortogonal_izolasyon_tam"])
        self.assertEqual(durum1.dogrulanan_teoremler, frozenset(hedefler))

        k_gerileme = "theorem zero_add_sol (n : Nat) : 0 + n = n := Nat.zero_add n\n"
        sha2 = mdp.sha256_metin(k_gerileme)
        aks2 = {"zero_add_sol": []}
        oz2 = mdp.aday_icin_ozet_uret(
            modul, kanonik, ("zero_add_sol",), k_gerileme, aks2, graf, ("aritmetik.lean",), sha2
        )
        yama2 = mdp.AdayYama(k_gerileme, ("aritmetik.lean",), sha2, ("zero_add_sol",), aks2, graf, oz2)
        karar2, durum2, rapor2 = mdp.dort_kapili_oz_degisim(durum1, yama2)
        self.assertEqual(karar2, "GERI_ALINDI")
        self.assertFalse(rapor2["kapi4_gecti"])
        self.assertEqual(durum2, durum1)

    def test_06_canli_lean436_surum_ve_harici_import_korluk_kaniti(self) -> None:
        manifest_yolu = PAKET_DIZINI / "kanit_manifest.json"
        if manifest_yolu.is_file():
            manifest = json.loads(manifest_yolu.read_text(encoding="utf-8"))
        else:
            manifest = mdp.tam_denetim_calistir(PAKET_DIZINI)

        canli_surum = mdp.canli_lean_surum_dogrula()
        self.assertTrue(canli_surum["resmi_surum_dogrulandi"])
        self.assertEqual(canli_surum["bulunan_surum"], "4.36.0")
        self.assertEqual(canli_surum["bulunan_commit"], "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9")

        lc_kayit = manifest["leanchecker_yeniden_oynatma"]
        self.assertTrue(lc_kayit["KAPI1_canli_denetim"]["calistirildi"])
        self.assertEqual(lc_kayit["KAPI1_canli_denetim"]["returncode"], 0)
        self.assertEqual(lc_kayit["EKSIK_ATAMA_minimal_yeniden_uretim"]["returncode"], 0)

        korluk = manifest["kapi1_harici_import_korluk_kaniti"]
        self.assertTrue(korluk["kapi1_yalniz_kaynak_taramasi"]["kapi1_gecti"])
        self.assertEqual(korluk["derleyici_warning_as_error_returncode"], 0)
        self.assertFalse(korluk["kapi2_meta_denetim_gecti"])
        self.assertEqual(korluk["kapi2_basarisiz_degismezler"], ["INV-03"])

        kayitlar = {k["bildirim"]: k for k in korluk["canli_print_axioms_kayitlari"]}
        self.assertEqual(
            kayitlar["AlpLab.HariciKorluk.hedef_temiz_kanit"]["aksiyomlar"],
            [],
        )
        self.assertEqual(
            kayitlar["AlpLab.HariciKorluk.hedef_harici_delik_aktarimi"]["aksiyomlar"],
            ["sorryAx"],
        )
        self.assertEqual(
            kayitlar["AlpLab.HariciKorluk.hedef_harici_reducebool_aktarimi"]["aksiyomlar"],
            ["Lean.ofReduceBool"],
        )
        yerel_karar_aks = kayitlar["AlpLab.HariciKorluk.hedef_harici_yerel_karar_aktarimi"]["aksiyomlar"]
        self.assertEqual(len(yerel_karar_aks), 1)
        self.assertIn("._native.native_decide.ax_", yerel_karar_aks[0])

        ana = manifest["ana_modul_canli_denetim"]
        self.assertEqual(ana["teorem_sayisi"], 19)
        self.assertEqual(ana["dort_kapili_oz_degisim_karari"], "TERFI_ONAYLANDI")
        for kayit in ana["canli_print_axioms_kayitlari"]:
            self.assertTrue(kayit["yalniz_izinli_standart_aksiyom"])
            self.assertTrue(mdp.gecerli_sha256_mi(kayit["stdout_sha256"]))

    def test_07_paket_dosyalarinda_sifir_ascii36_ve_sha256_tutarliligi(self) -> None:
        manifest_yolu = PAKET_DIZINI / "kanit_manifest.json"
        self.assertTrue(manifest_yolu.is_file())
        veri = json.loads(manifest_yolu.read_text(encoding="utf-8"))
        self.assertGreaterEqual(len(veri["dosya_envanteri"]), 8)
        for kayit in veri["dosya_envanteri"]:
            self.assertEqual(kayit["ascii36_sayisi"], 0, f"ASCII-36 bulundu: {kayit['yol']}")
            yerel_ad = Path(kayit["yol"]).name
            gercek_sha = mdp.sha256_dosya(PAKET_DIZINI / yerel_ad)
            self.assertEqual(kayit["sha256"], gercek_sha, f"SHA-256 uyusmazligi: {yerel_ad}")
        self.assertEqual(mdp.ascii_para_sembolu_sayisi(manifest_yolu.read_text(encoding="utf-8")), 0)


if __name__ == "__main__":
    unittest.main(verbosity=2)
