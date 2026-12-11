# SPDX-License-Identifier: MIT
"""Unittest CI suite for formal/meta_denetci (STRAT-D33DC65B6D)."""

from __future__ import annotations

import json
from pathlib import Path
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
META_DENETCI_DIR = REPO_ROOT / "formal" / "meta_denetci"
if str(META_DENETCI_DIR) not in sys.path:
    sys.path.insert(0, str(META_DENETCI_DIR))

import meta_denetci_paketi as mdp  # noqa: E402


class TestMetaDenetciKapi1CanliBridge(unittest.TestCase):
    def test_01_yorum_dizge_ve_karakter_arindirma(self) -> None:
        kaynak = (
            "theorem t1 (h' : Char = Char) : Char = Char := by\n"
            "  /- dis /- ic sorry -/ son -/\n"
            "  have c : Char := '\"' -- axiom\n"
            "  exact h'\n"
        )
        temiz, hata = mdp.sozcuksel_arindir(kaynak)
        self.assertIsNone(hata)
        self.assertIsNotNone(temiz)
        jetonlar = mdp.jetonlastir(temiz or "")
        self.assertIn("h'", jetonlar)
        self.assertNotIn("sorry", jetonlar)
        self.assertNotIn("axiom", jetonlar)

    def test_02_kalip_esleme_eksik_atama_duzeltmesi(self) -> None:
        kaynak = (META_DENETCI_DIR / "EKSIK_ATAMA_minimal_yeniden_uretim.lean").read_text(encoding="utf-8")
        eski = mdp.yapisal_cozumle_eski_hatali(kaynak)
        self.assertFalse(eski.gecerli)
        self.assertEqual(eski.hata_kodu, "EKSIK_ATAMA:sag_sifir_toplam")
        yeni = mdp.yapisal_cozumle(kaynak)
        self.assertTrue(yeni.gecerli)
        self.assertEqual(len(yeni.teoremler), 2)

    def test_03_manifest_harici_korluk_ve_sha256_dogrulamasi(self) -> None:
        manifest_yolu = META_DENETCI_DIR / "kanit_manifest.json"
        self.assertTrue(manifest_yolu.is_file())
        veri = json.loads(manifest_yolu.read_text(encoding="utf-8"))
        self.assertEqual(veri["lean_surum_dogrulamasi"]["bulunan_surum"], "4.36.0")
        korluk = veri["kapi1_harici_import_korluk_kaniti"]
        self.assertTrue(korluk["kapi1_yalniz_kaynak_taramasi"]["kapi1_gecti"])
        self.assertFalse(korluk["kapi2_meta_denetim_gecti"])
        self.assertEqual(korluk["kapi2_basarisiz_degismezler"], ["INV-03"])
        for dosya in veri["dosya_envanteri"]:
            self.assertEqual(dosya["ascii36_sayisi"], 0)
            ad = Path(dosya["yol"]).name
            self.assertEqual(mdp.sha256_dosya(META_DENETCI_DIR / ad), dosya["sha256"])


if __name__ == "__main__":
    unittest.main()
