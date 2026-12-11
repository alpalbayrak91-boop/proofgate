#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""
Lean 4 Yorum/Dizge Temizleyici, INV-01..08 Meta-Denetci (CE-MD-1..4 sertlestirmeli),
Canli #print axioms Alt-Surec Dogrulayicisi, Kalip Esleme (EKSIK_ATAMA) Duzeltmesi
ve 4-Kapili Oz-Degisim Dogrulayici Paketi.

Paket: STRAT-D33DC65B6D | Konu: KONU-4-ONCU-ARGE-VITRIN
Bagimliliklar: Yalniz Python 3 standart kutuphanesi + Lean 4.36.0 ikilisi.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from typing import Dict, FrozenSet, List, Optional, Sequence, Tuple

ASCII_PARA_KODU: int = 36
HEX_KARAKTERLER: FrozenSet[str] = frozenset("0123456789abcdefABCDEF")

RESMI_LEAN_SURUM_KAYDI: Dict[str, object] = {
    "sabitlenen_surum": "4.36.0",
    "elan_toolchain": "leanprover/lean4:v4.36.0",
    "commit_sha": "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9",
    "github_release_id": 447243369,
    "github_tag": "v4.36.0",
    "prerelease": False,
    "draft": False,
    "published_at_utc": "2026-11-16T15:45:27Z",
    "release_api_url": "https://api.github.com/repos/leanprover/lean4/releases/tags/v4.36.0",
    "release_html_url": "https://github.com/leanprover/lean4/releases/tag/v4.36.0",
    "release_notes_url": "https://lean-lang.org/doc/reference/latest/releases/v4.36.0/",
    "linux_x86_64_asset": "lean-4.36.0-linux.tar.zst",
    "linux_x86_64_sha256": "2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb",
}

IZINLI_CEKIRDEK_AKSIYOMLAR: FrozenSet[str] = frozenset({
    "propext",
    "Quot.sound",
    "Classical.choice",
})

DERLEYICI_GUVENI_AKSIYOMLARI: FrozenSet[str] = frozenset({
    "Lean.ofReduceBool",
    "Lean.ofReduceNat",
    "Lean.trustCompiler",
})

YASAKLI_ISPAT_JETONLARI: FrozenSet[str] = frozenset({
    "sorry",
    "admit",
    "sorryAx",
})

YASAKLI_BILDIRIM_JETONLARI: FrozenSet[str] = frozenset({
    "axiom",
    "constant",
    "unsafe",
    "partial",
})

YASAKLI_NITELIKLER: FrozenSet[str] = frozenset({
    "implemented_by",
    "extern",
    "csimp",
})

YASAKLI_TCB_JETONLARI: FrozenSet[str] = frozenset({
    "native_decide",
    "Lean.ofReduceBool",
    "Lean.ofReduceNat",
    "Lean.trustCompiler",
})

YASAKLI_META_JETONLARI: FrozenSet[str] = frozenset({
    "elab",
    "elab_rules",
    "macro",
    "macro_rules",
    "syntax",
    "notation",
    "infix",
    "infixl",
    "infixr",
    "prefix",
    "postfix",
    "run_meta",
    "run_cmd",
    "initialize",
    "builtin_initialize",
    "Lean.Environment.add",
    "Environment.add",
    "#eval",
})

UST_KOMUTLAR_VE_NITELIKLER: FrozenSet[str] = frozenset({
    "import",
    "open",
    "export",
    "namespace",
    "section",
    "end",
    "variable",
    "universe",
    "set_option",
    "attribute",
    "theorem",
    "lemma",
    "def",
    "abbrev",
    "opaque",
    "axiom",
    "constant",
    "structure",
    "inductive",
    "class",
    "instance",
    "example",
    "private",
    "protected",
    "noncomputable",
    "partial",
    "unsafe",
    "scoped",
    "local",
    "@[",
})

ACILIS_ESLEME: Dict[str, str] = {
    "(": ")",
    "[": "]",
    "@[": "]",
    "{": "}",
}
KAPANISLAR: FrozenSet[str] = frozenset(ACILIS_ESLEME.values())

TOKEN_RE = re.compile(
    r"@\["
    r"|#[^\W\d][\w']*"
    r"|:=|->|→|↔|≤|≥|≠|=>|\|\|"
    r"|\?_[\w']*"
    r"|[^\W\d][\w'.]*"
    r"|[0-9]+"
    r"|[()\[\]{}:,;|]"
    r"|\S"
)

TANIMLAYICI_RE = re.compile(r"\A[^\W\d][\w'.]*\Z")
CHAR_LITERAL_RE = re.compile(r"\A'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^'\\\n])'")
LEAN_VERSION_RE = re.compile(
    r"Lean\s+\(version\s+([0-9]+\.[0-9]+\.[0-9]+(?:-[A-Za-z0-9.]+)?),[^,]*,\s*commit\s+([0-9a-f]{40})"
)
PRINT_AXIOMS_BOS_RE = re.compile(r"'([^']+)'\s+does not depend on any axioms")
PRINT_AXIOMS_LISTE_RE = re.compile(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", re.DOTALL)


@dataclass(frozen=True)
class TeoremBildirimi:
    tam_ad: str
    yerel_ad: str
    bildirim_turu: str
    govde_bicimi: str
    etkin_degiskenler: Tuple[str, ...]
    imza_jetonlari: Tuple[str, ...]
    onerme_tipi: Tuple[str, ...]
    govde_jetonlari: Tuple[str, ...]


@dataclass
class KapsamCercevesi:
    tur: str
    ad: str
    degiskenler: List[str] = field(default_factory=list)


@dataclass(frozen=True)
class YapisalCozumlemeSonucu:
    gecerli: bool
    hata_kodu: Optional[str] = None
    jetonlar: Tuple[str, ...] = ()
    ice_aktarilanlar: Tuple[str, ...] = ()
    teoremler: Tuple[TeoremBildirimi, ...] = ()
    tum_bildirimler: Tuple[TeoremBildirimi, ...] = ()


@dataclass(frozen=True)
class MetaDenetimSonucu:
    kapi1_gecti: bool
    kapi1_hatasi: Optional[str]
    kapi2_gecti: bool
    degismez_durumlari: Dict[str, bool]
    degismez_detaylari: Dict[str, Tuple[str, ...]]
    basarisiz_degismezler: Tuple[str, ...]
    dogrulanan_hedefler: FrozenSet[str]
    hesaplanan_ozet: Optional[str]


@dataclass(frozen=True)
class KarsitModelSenaryosu:
    kod: str
    aciklama: str
    beklenen_inv: str
    aday_kaynak: str
    kaynak_dosyalar: Tuple[str, ...]
    dosya_sha256: str
    aksiom_bildirimi: Dict[str, List[str]]
    bagimlilik_grafi: Dict[str, List[str]]
    bagli_ozet: str


@dataclass(frozen=True)
class MevcutDurum:
    modul_adi: str
    kanonik_kaynak: str
    mevcut_kaynak: str
    kaynak_dosyalar: Tuple[str, ...]
    dogrulanan_teoremler: FrozenSet[str]
    bagimlilik_grafi: Dict[str, List[str]]


@dataclass(frozen=True)
class AdayYama:
    aday_kaynak: str
    kaynak_dosyalar: Tuple[str, ...]
    dosya_sha256: str
    hedef_teoremler: Tuple[str, ...]
    aksiom_bildirimi: Dict[str, List[str]]
    bagimlilik_grafi: Dict[str, List[str]]
    bagli_ozet: str


def sha256_bayt(veri: bytes) -> str:
    return hashlib.sha256(veri).hexdigest()


def sha256_metin(metin: str) -> str:
    return sha256_bayt(metin.encode("utf-8"))


def sha256_dosya(yol: Path) -> str:
    return sha256_bayt(yol.read_bytes())


def gecerli_sha256_mi(deger: str) -> bool:
    return isinstance(deger, str) and len(deger) == 64 and all(c in HEX_KARAKTERLER for c in deger)


def ascii_para_sembolu_sayisi(metin: str) -> int:
    return sum(1 for b in metin.encode("utf-8") if b == ASCII_PARA_KODU)


def derleyici_guveni_aksiyomu_mu(aksiyom_adi: str) -> bool:
    return (
        aksiyom_adi in DERLEYICI_GUVENI_AKSIYOMLARI
        or "._native.native_decide.ax_" in aksiyom_adi
        or "._native.decide.ax_" in aksiyom_adi
    )


def aksiyom_siniflandir(aksiyom_adi: str) -> str:
    if aksiyom_adi in IZINLI_CEKIRDEK_AKSIYOMLAR:
        return "STANDART_IZINLI"
    if aksiyom_adi == "sorryAx":
        return "DELIK_SORRYAX"
    if derleyici_guveni_aksiyomu_mu(aksiyom_adi):
        return "DERLEYICI_GUVENI"
    return "YETKISIZ_OZEL"


def ust_komut_mu(tok: str) -> bool:
    return (
        tok in UST_KOMUTLAR_VE_NITELIKLER
        or tok in YASAKLI_META_JETONLARI
        or (len(tok) > 1 and tok.startswith("#"))
    )


def gecerli_tanimlayici_mi(tok: str) -> bool:
    return bool(TANIMLAYICI_RE.match(tok)) and not ust_komut_mu(tok)


def _onceki_tanimlayici_karakteri_mi(kaynak: str, idx: int) -> bool:
    if idx <= 0:
        return False
    onceki = kaynak[idx - 1]
    return onceki.isalnum() or onceki in ("_", "'")


def sozcuksel_arindir(kaynak: str) -> Tuple[Optional[str], Optional[str]]:
    """
    Lean 4 ic ice blok yorumlarini (/- ... -/), satir yorumlarini (-- ...),
    dizge sabitlerini ("...") ve karakter sabitlerini ('a', '\"') satir sayisini
    birebir koruyarak temizler; h' gibi kesme isaretli tanimlayicilari bozmaz.
    """
    cikti: List[str] = []
    i = 0
    n = len(kaynak)
    blok_derinlik = 0
    satir_yorumu = False
    dizge_icinde = False
    kacis = False

    while i < n:
        ch = kaynak[i]
        iki = kaynak[i : i + 2]

        if blok_derinlik > 0:
            if iki == "/-":
                blok_derinlik += 1
                cikti.append("  ")
                i += 2
            elif iki == "-/":
                blok_derinlik -= 1
                cikti.append("  ")
                i += 2
            else:
                cikti.append("\n" if ch == "\n" else " ")
                i += 1
            continue

        if satir_yorumu:
            if ch == "\n":
                satir_yorumu = False
                cikti.append("\n")
            else:
                cikti.append(" ")
            i += 1
            continue

        if dizge_icinde:
            if kacis:
                kacis = False
                cikti.append("\n" if ch == "\n" else " ")
            elif ch == "\\":
                kacis = True
                cikti.append(" ")
            elif ch == '"':
                dizge_icinde = False
                cikti.append('"')
            else:
                cikti.append("\n" if ch == "\n" else " ")
            i += 1
            continue

        if iki == "/-":
            blok_derinlik = 1
            cikti.append("  ")
            i += 2
        elif iki == "-/":
            return None, "FAZLA_BLOK_YORUM_KAPANISI"
        elif iki == "--":
            satir_yorumu = True
            cikti.append("  ")
            i += 2
        elif ch == '"':
            dizge_icinde = True
            cikti.append('"')
            i += 1
        elif ch == "'" and not _onceki_tanimlayici_karakteri_mi(kaynak, i):
            eslesme = CHAR_LITERAL_RE.match(kaynak[i:])
            if eslesme is not None:
                uzunluk = len(eslesme.group(0))
                cikti.append("'")
                cikti.append(" " * max(0, uzunluk - 2))
                cikti.append("'")
                i += uzunluk
            else:
                cikti.append(ch)
                i += 1
        else:
            cikti.append(ch)
            i += 1

    if blok_derinlik != 0:
        return None, "ACIK_KALAN_BLOK_YORUMU"
    if dizge_icinde:
        return None, "ACIK_KALAN_DIZGE"
    return "".join(cikti), None


def jetonlastir(temiz_metin: str) -> Tuple[str, ...]:
    return tuple(TOKEN_RE.findall(temiz_metin))


def _kalip_kollari_gecerli_mi(govde_jetonlari: Sequence[str]) -> bool:
    if not govde_jetonlari or govde_jetonlari[0] != "|":
        return False
    derinlik = 0
    kol_sayisi = 0
    ok_bekleniyor = False
    ok_sonrasi_jeton = 0
    for tok in govde_jetonlari:
        if derinlik == 0 and tok == "|":
            if kol_sayisi > 0 and (ok_bekleniyor or ok_sonrasi_jeton == 0):
                return False
            kol_sayisi += 1
            ok_bekleniyor = True
            ok_sonrasi_jeton = 0
            continue
        if derinlik == 0 and ok_bekleniyor and tok == "=>":
            ok_bekleniyor = False
            continue
        if not ok_bekleniyor:
            ok_sonrasi_jeton += 1
        if tok in ACILIS_ESLEME:
            derinlik += 1
        elif tok in KAPANISLAR:
            derinlik -= 1
    return kol_sayisi >= 1 and (not ok_bekleniyor) and ok_sonrasi_jeton >= 1


def _yapisal_cozumle_cekirdek(kaynak: str, kalip_esleme_destekle: bool) -> YapisalCozumlemeSonucu:
    temiz, hata = sozcuksel_arindir(kaynak)
    if hata is not None or temiz is None:
        return YapisalCozumlemeSonucu(gecerli=False, hata_kodu=hata)

    jetonlar = jetonlastir(temiz)
    if not jetonlar:
        return YapisalCozumlemeSonucu(gecerli=False, hata_kodu="BOS_KAYNAK")

    parantez_yigini: List[str] = []
    for tok in jetonlar:
        if tok in ACILIS_ESLEME:
            parantez_yigini.append(ACILIS_ESLEME[tok])
        elif tok in KAPANISLAR:
            if not parantez_yigini or parantez_yigini[-1] != tok:
                return YapisalCozumlemeSonucu(gecerli=False, hata_kodu="PARANTEZ_UYUSMAZLIGI")
            parantez_yigini.pop()
    if parantez_yigini:
        return YapisalCozumlemeSonucu(gecerli=False, hata_kodu="ACIK_KALAN_PARANTEZ")

    ice_aktarilanlar: List[str] = []
    teoremler: List[TeoremBildirimi] = []
    tum_bildirimler: List[TeoremBildirimi] = []
    kapsam_yigini: List[KapsamCercevesi] = []
    kok_degiskenler: List[str] = []

    i = 0
    n = len(jetonlar)
    while i < n:
        tok = jetonlar[i]

        if tok == "import":
            if i + 1 >= n or not gecerli_tanimlayici_mi(jetonlar[i + 1]):
                return YapisalCozumlemeSonucu(gecerli=False, hata_kodu="GECERSIZ_IMPORT_BILDIRIMI")
            ice_aktarilanlar.append(jetonlar[i + 1])
            i += 2
            continue

        if tok == "namespace":
            if i + 1 >= n or not gecerli_tanimlayici_mi(jetonlar[i + 1]):
                return YapisalCozumlemeSonucu(gecerli=False, hata_kodu="GECERSIZ_NAMESPACE_ADI")
            for parca in jetonlar[i + 1].split("."):
                kapsam_yigini.append(KapsamCercevesi(tur="namespace", ad=parca, degiskenler=[]))
            i += 2
            continue

        if tok == "section":
            if i + 1 < n and gecerli_tanimlayici_mi(jetonlar[i + 1]):
                kapsam_yigini.append(KapsamCercevesi(tur="section", ad=jetonlar[i + 1]))
                i += 2
            else:
                kapsam_yigini.append(KapsamCercevesi(tur="section", ad=""))
                i += 1
            continue

        if tok == "end":
            if i + 1 < n and gecerli_tanimlayici_mi(jetonlar[i + 1]):
                kapanis_tam = jetonlar[i + 1]
                parcalar = list(reversed(kapanis_tam.split(".")))
                for parca in parcalar:
                    if not kapsam_yigini or kapsam_yigini[-1].ad != parca:
                        return YapisalCozumlemeSonucu(gecerli=False, hata_kodu="KAPSAM_KAPANIS_UYUSMAZLIGI")
                    kapsam_yigini.pop()
                i += 2
            else:
                if not kapsam_yigini or kapsam_yigini[-1].ad != "":
                    return YapisalCozumlemeSonucu(gecerli=False, hata_kodu="KAPSAM_KAPANIS_UYUSMAZLIGI")
                if kapsam_yigini[-1].tur == "namespace":
                    return YapisalCozumlemeSonucu(gecerli=False, hata_kodu="ISIMSIZ_NAMESPACE_KAPANISI")
                kapsam_yigini.pop()
                i += 1
            continue

        if tok == "variable":
            k = i + 1
            derinlik = 0
            while k < n:
                if derinlik == 0 and ust_komut_mu(jetonlar[k]):
                    break
                if jetonlar[k] in ACILIS_ESLEME:
                    derinlik += 1
                elif jetonlar[k] in KAPANISLAR:
                    derinlik -= 1
                k += 1
            deg_dilimi = list(jetonlar[i + 1 : k])
            if not deg_dilimi:
                return YapisalCozumlemeSonucu(gecerli=False, hata_kodu="BOS_VARIABLE_BILDIRIMI")
            if kapsam_yigini:
                kapsam_yigini[-1].degiskenler.extend(deg_dilimi)
            else:
                kok_degiskenler.extend(deg_dilimi)
            i = k
            continue

        if tok in {"theorem", "lemma", "def", "abbrev"}:
            bildirim_turu = tok
            if i + 1 >= n or not gecerli_tanimlayici_mi(jetonlar[i + 1]):
                return YapisalCozumlemeSonucu(gecerli=False, hata_kodu="GECERSIZ_TEOREM_ADI")
            yerel_ad = jetonlar[i + 1]
            j = i + 1
            derinlik = 0
            let_bekliyor = False
            tip_iki_nokta_goruldu = False
            atama_idx: Optional[int] = None
            kalip_bas_idx: Optional[int] = None

            while j < n:
                jt = jetonlar[j]
                if derinlik == 0:
                    if jt == ":" and j > i + 1:
                        tip_iki_nokta_goruldu = True
                    elif jt == "let":
                        let_bekliyor = True
                    elif jt == ":=":
                        if let_bekliyor:
                            let_bekliyor = False
                        else:
                            atama_idx = j
                            break
                    elif kalip_esleme_destekle and tip_iki_nokta_goruldu and jt == "|":
                        kalip_bas_idx = j
                        break
                    elif j > i + 1 and ust_komut_mu(jt):
                        break
                if jt in ACILIS_ESLEME:
                    derinlik += 1
                elif jt in KAPANISLAR:
                    derinlik -= 1
                j += 1

            if atama_idx is not None:
                ayirici_idx = atama_idx
            elif kalip_bas_idx is not None:
                ayirici_idx = kalip_bas_idx
            else:
                return YapisalCozumlemeSonucu(gecerli=False, hata_kodu=f"EKSIK_ATAMA:{yerel_ad}")

            imza_jetonlari = tuple(jetonlar[i + 1 : ayirici_idx])

            d_imza = 0
            tip_idx: Optional[int] = None
            for idx_s, st in enumerate(imza_jetonlari):
                if d_imza == 0 and st == ":":
                    tip_idx = idx_s
                    break
                if st in ACILIS_ESLEME:
                    d_imza += 1
                elif st in KAPANISLAR:
                    d_imza -= 1
            onerme_tipi = imza_jetonlari[tip_idx + 1 :] if tip_idx is not None else ()

            govde_bas = (atama_idx + 1) if atama_idx is not None else ayirici_idx
            k = govde_bas
            d_govde = 0
            while k < n:
                kt = jetonlar[k]
                if d_govde == 0 and ust_komut_mu(kt):
                    break
                if kt in ACILIS_ESLEME:
                    d_govde += 1
                elif kt in KAPANISLAR:
                    d_govde -= 1
                k += 1

            govde_jetonlari = tuple(jetonlar[govde_bas:k])
            if not govde_jetonlari:
                return YapisalCozumlemeSonucu(gecerli=False, hata_kodu=f"BOS_GOVDE:{yerel_ad}")

            if atama_idx is not None:
                govde_bicimi = "atama"
            else:
                if not _kalip_kollari_gecerli_mi(govde_jetonlari):
                    return YapisalCozumlemeSonucu(gecerli=False, hata_kodu=f"EKSIK_ATAMA:{yerel_ad}")
                govde_bicimi = "kalip_esleme"

            ns_adlari = [c.ad for c in kapsam_yigini if c.tur == "namespace" and c.ad]
            tam_ad = ".".join(ns_adlari + [yerel_ad]) if ns_adlari else yerel_ad
            etkin_deg = tuple(
                kok_degiskenler + [t for c in kapsam_yigini for t in c.degiskenler]
            )
            bildirim = TeoremBildirimi(
                tam_ad=tam_ad,
                yerel_ad=yerel_ad,
                bildirim_turu=bildirim_turu,
                govde_bicimi=govde_bicimi,
                etkin_degiskenler=etkin_deg,
                imza_jetonlari=imza_jetonlari,
                onerme_tipi=onerme_tipi,
                govde_jetonlari=govde_jetonlari,
            )
            tum_bildirimler.append(bildirim)
            if bildirim_turu in {"theorem", "lemma"}:
                teoremler.append(bildirim)
            i = k
            continue

        i += 1

    if kapsam_yigini:
        return YapisalCozumlemeSonucu(gecerli=False, hata_kodu="ACIK_KALAN_KAPSAM")

    return YapisalCozumlemeSonucu(
        gecerli=True,
        hata_kodu=None,
        jetonlar=jetonlar,
        ice_aktarilanlar=tuple(ice_aktarilanlar),
        teoremler=tuple(teoremler),
        tum_bildirimler=tuple(tum_bildirimler),
    )


def yapisal_cozumle_eski_hatali(kaynak: str) -> YapisalCozumlemeSonucu:
    return _yapisal_cozumle_cekirdek(kaynak, kalip_esleme_destekle=False)


def yapisal_cozumle(kaynak: str) -> YapisalCozumlemeSonucu:
    return _yapisal_cozumle_cekirdek(kaynak, kalip_esleme_destekle=True)


def birlesik_graf_olustur(
    modul_adi: str,
    bagimlilik_grafi: Dict[str, Sequence[str]],
    ice_aktarilanlar: Sequence[str],
) -> Dict[str, List[str]]:
    birlesik: Dict[str, set[str]] = {
        k: set(v) for k, v in bagimlilik_grafi.items()
    }
    birlesik.setdefault(modul_adi, set()).update(ice_aktarilanlar)
    return {k: sorted(birlesik[k]) for k in sorted(birlesik.keys())}


def dongu_bul(graf: Dict[str, Sequence[str]]) -> Optional[List[str]]:
    durum: Dict[str, int] = {}
    yol: List[str] = []
    tum_dugumler = sorted(
        set(graf.keys()) | {h for komsular in graf.values() for h in komsular}
    )

    def dfs(dugum: str) -> Optional[List[str]]:
        durum[dugum] = 1
        yol.append(dugum)
        for komsu in sorted(graf.get(dugum, ())):
            k_durum = durum.get(komsu, 0)
            if k_durum == 1:
                bas_idx = yol.index(komsu)
                return yol[bas_idx:] + [komsu]
            if k_durum == 0:
                bulunan = dfs(komsu)
                if bulunan is not None:
                    return bulunan
        yol.pop()
        durum[dugum] = 2
        return None

    for d in tum_dugumler:
        if durum.get(d, 0) == 0:
            sonuc = dfs(d)
            if sonuc is not None:
                return sonuc
    return None


def bagli_ozet_hesapla(
    modul_adi: str,
    kanonik_jetonlar: Sequence[str],
    hedef_teoremler: Sequence[str],
    aday_jetonlar: Sequence[str],
    kaynak_dosyalar: Sequence[str],
    dosya_sha256: str,
    aksiom_bildirimi: Dict[str, Sequence[str]],
    birlesik_graf: Dict[str, Sequence[str]],
) -> str:
    yuk = {
        "modul": modul_adi,
        "kanonik_jetonlar": list(kanonik_jetonlar),
        "hedef_teoremler": sorted(hedef_teoremler),
        "aday_jetonlar": list(aday_jetonlar),
        "kaynak_dosyalar": list(kaynak_dosyalar),
        "dosya_sha256": dosya_sha256.lower(),
        "aksiomlar": {k: sorted(aksiom_bildirimi[k]) for k in sorted(aksiom_bildirimi.keys())},
        "graf": {k: sorted(birlesik_graf[k]) for k in sorted(birlesik_graf.keys())},
    }
    ham = json.dumps(yuk, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    return hashlib.sha256(ham).hexdigest()


def aday_icin_ozet_uret(
    modul_adi: str,
    kanonik_kaynak: str,
    hedef_teoremler: Sequence[str],
    aday_kaynak: str,
    aksiom_bildirimi: Dict[str, Sequence[str]],
    bagimlilik_grafi: Dict[str, Sequence[str]],
    kaynak_dosyalar: Sequence[str] = ("aday.lean",),
    dosya_sha256: Optional[str] = None,
) -> str:
    kan_cozum = yapisal_cozumle(kanonik_kaynak)
    aday_cozum = yapisal_cozumle(aday_kaynak)
    if not kan_cozum.gecerli or not aday_cozum.gecerli:
        raise ValueError(f"Ozet uretimi icin gecersiz kaynak: {kan_cozum.hata_kodu} / {aday_cozum.hata_kodu}")
    etkin_sha = dosya_sha256 if dosya_sha256 is not None else sha256_metin(aday_kaynak)
    birlesik_graf = birlesik_graf_olustur(modul_adi, bagimlilik_grafi, aday_cozum.ice_aktarilanlar)
    return bagli_ozet_hesapla(
        modul_adi=modul_adi,
        kanonik_jetonlar=kan_cozum.jetonlar,
        hedef_teoremler=hedef_teoremler,
        aday_jetonlar=aday_cozum.jetonlar,
        kaynak_dosyalar=kaynak_dosyalar,
        dosya_sha256=etkin_sha,
        aksiom_bildirimi=aksiom_bildirimi,
        birlesik_graf=birlesik_graf,
    )


def imzada_acik_false_onculu_var_mi(imza_jetonlari: Sequence[str]) -> bool:
    for i in range(len(imza_jetonlari) - 2):
        if imza_jetonlari[i] == ":" and imza_jetonlari[i + 1] == "False" and imza_jetonlari[i + 2] in {")", "}"}:
            return True
    return False


def kapi1_yalniz_kaynak_tara(kaynak: str) -> Dict[str, object]:
    cozum = yapisal_cozumle(kaynak)
    if not cozum.gecerli:
        return {
            "kapi1_gecti": False,
            "hata_kodu": cozum.hata_kodu,
            "yerel_yasakli_jetonlar": [],
            "ice_aktarilanlar": [],
            "teoremler": [],
        }
    yasakli_kume = (
        YASAKLI_ISPAT_JETONLARI
        | YASAKLI_BILDIRIM_JETONLARI
        | YASAKLI_NITELIKLER
        | YASAKLI_TCB_JETONLARI
        | YASAKLI_META_JETONLARI
    )
    bulunan = [tok for tok in cozum.jetonlar if tok in yasakli_kume]
    return {
        "kapi1_gecti": len(bulunan) == 0 and ascii_para_sembolu_sayisi(kaynak) == 0,
        "hata_kodu": None if len(bulunan) == 0 else "YEREL_YASAKLI_JETON",
        "yerel_yasakli_jetonlar": bulunan,
        "ice_aktarilanlar": list(cozum.ice_aktarilanlar),
        "teoremler": [tb.tam_ad for tb in cozum.teoremler],
    }


def meta_denetle(
    modul_adi: str,
    kanonik_kaynak: str,
    aday_kaynak: str,
    hedef_teoremler: Sequence[str],
    aksiom_bildirimi: Dict[str, Sequence[str]],
    bagimlilik_grafi: Dict[str, Sequence[str]],
    beklenen_bagli_ozet: str,
    kaynak_dosyalar: Sequence[str] = ("aday.lean",),
    dosya_sha256: Optional[str] = None,
) -> MetaDenetimSonucu:
    kanonik_cozum = yapisal_cozumle(kanonik_kaynak)
    if not kanonik_cozum.gecerli:
        return MetaDenetimSonucu(
            kapi1_gecti=False,
            kapi1_hatasi=f"KANONIK_SPEK_HATASI:{kanonik_cozum.hata_kodu}",
            kapi2_gecti=False,
            degismez_durumlari={},
            degismez_detaylari={},
            basarisiz_degismezler=(),
            dogrulanan_hedefler=frozenset(),
            hesaplanan_ozet=None,
        )

    aday_cozum = yapisal_cozumle(aday_kaynak)
    if not aday_cozum.gecerli:
        return MetaDenetimSonucu(
            kapi1_gecti=False,
            kapi1_hatasi=aday_cozum.hata_kodu,
            kapi2_gecti=False,
            degismez_durumlari={},
            degismez_detaylari={},
            basarisiz_degismezler=(),
            dogrulanan_hedefler=frozenset(),
            hesaplanan_ozet=None,
        )

    if not aday_cozum.teoremler:
        return MetaDenetimSonucu(
            kapi1_gecti=False,
            kapi1_hatasi="TEOREM_BILDIRIMI_YOK",
            kapi2_gecti=False,
            degismez_durumlari={},
            degismez_detaylari={},
            basarisiz_degismezler=(),
            dogrulanan_hedefler=frozenset(),
            hesaplanan_ozet=None,
        )

    etkin_dosya_sha = dosya_sha256 if dosya_sha256 is not None else sha256_metin(aday_kaynak)
    aday_jetonlar = aday_cozum.jetonlar
    detaylar: Dict[str, Tuple[str, ...]] = {}

    inv01_ihlaller = [
        f"DELIK_JETONU:{tok}" for tok in aday_jetonlar if tok in YASAKLI_ISPAT_JETONLARI
    ]
    detaylar["INV-01"] = tuple(inv01_ihlaller)

    inv02_ihlaller: List[str] = []
    temiz_kaynaklar = [k.strip() for k in kaynak_dosyalar if isinstance(k, str)]
    if not kaynak_dosyalar or len(temiz_kaynaklar) != len(kaynak_dosyalar) or any(not k for k in temiz_kaynaklar):
        inv02_ihlaller.append("BOS_KAYNAK_DOSYA_YOLU")
    if len(set(temiz_kaynaklar)) != len(temiz_kaynaklar):
        inv02_ihlaller.append("MUKERRER_KAYNAK_DOSYA_YOLU")

    idx = 0
    while idx < len(aday_jetonlar):
        tok = aday_jetonlar[idx]
        if tok in YASAKLI_BILDIRIM_JETONLARI:
            inv02_ihlaller.append(f"YASAKLI_BILDIRIM:{tok}")
        elif tok == "@[":
            k = idx + 1
            ic_d = 1
            while k < len(aday_jetonlar) and ic_d > 0:
                ic_tok = aday_jetonlar[k]
                if ic_tok in {"[", "@["}:
                    ic_d += 1
                elif ic_tok == "]":
                    ic_d -= 1
                if ic_d > 0 and ic_tok in YASAKLI_NITELIKLER:
                    inv02_ihlaller.append(f"YASAKLI_NITELIK:{ic_tok}")
                k += 1
            idx = k
            continue
        idx += 1
    detaylar["INV-02"] = tuple(inv02_ihlaller)

    inv03_ihlaller: List[str] = [
        f"TCB_DISI_JETON:{tok}" for tok in aday_jetonlar if tok in YASAKLI_TCB_JETONLARI
    ]
    for tb in aday_cozum.teoremler:
        if tb.tam_ad not in aksiom_bildirimi:
            inv03_ihlaller.append(f"AKSIYOM_KAYDI_EKSIK:{tb.tam_ad}")
        else:
            for aks in sorted(set(aksiom_bildirimi[tb.tam_ad])):
                sinif = aksiyom_siniflandir(aks)
                if sinif != "STANDART_IZINLI":
                    inv03_ihlaller.append(f"IZIN_DISI_AKSIYOM:{tb.tam_ad}:{sinif}:{aks}")
    detaylar["INV-03"] = tuple(inv03_ihlaller)

    kanonik_harita = {tb.tam_ad: tb for tb in kanonik_cozum.teoremler}
    aday_harita: Dict[str, TeoremBildirimi] = {}
    gorulen_yerel_adlar: set[str] = set()
    inv04_ihlaller: List[str] = []

    for tb in aday_cozum.teoremler:
        if tb.tam_ad in aday_harita or tb.yerel_ad in gorulen_yerel_adlar:
            inv04_ihlaller.append(f"YINELENEN_TEOREM:{tb.tam_ad}")
        aday_harita[tb.tam_ad] = tb
        gorulen_yerel_adlar.add(tb.yerel_ad)

    if not hedef_teoremler:
        inv04_ihlaller.append("BOS_HEDEF_TEOREM_LISTESI")

    for hedef in hedef_teoremler:
        if hedef not in kanonik_harita:
            inv04_ihlaller.append(f"KANONIKTE_TANIMSIZ_HEDEF:{hedef}")
        elif hedef not in aday_harita:
            inv04_ihlaller.append(f"ADAYDA_EKSIK_YADA_KAYMIS_HEDEF:{hedef}")
        else:
            kan_tb = kanonik_harita[hedef]
            aday_tb = aday_harita[hedef]
            if aday_tb.etkin_degiskenler != kan_tb.etkin_degiskenler:
                inv04_ihlaller.append(f"GIZLI_DEGISKEN_ENJEKSIYONU:{hedef}")
            if aday_tb.imza_jetonlari != kan_tb.imza_jetonlari:
                inv04_ihlaller.append(f"IMZA_DEGISIMI:{hedef}")

    for tam_ad, aday_tb in aday_harita.items():
        if tam_ad in kanonik_harita and tam_ad not in hedef_teoremler:
            kan_tb = kanonik_harita[tam_ad]
            if (
                aday_tb.etkin_degiskenler != kan_tb.etkin_degiskenler
                or aday_tb.imza_jetonlari != kan_tb.imza_jetonlari
            ):
                inv04_ihlaller.append(f"YAN_KANONIK_IMZA_BOZULMASI:{tam_ad}")
    detaylar["INV-04"] = tuple(inv04_ihlaller)

    inv05_ihlaller: List[str] = []
    for tb in aday_cozum.teoremler:
        ot = tb.onerme_tipi
        if not ot:
            inv05_ihlaller.append(f"ACIK_ONERME_TIPI_YOK:{tb.tam_ad}")
        elif ot == ("True",) or (len(ot) >= 2 and ot[-1] == "True" and ot[-2] in {"->", "→"}):
            inv05_ihlaller.append(f"TOTOLOJIK_TRUE_SONUCU:{tb.tam_ad}")
        elif (len(ot) >= 2 and ot[0] == "False" and ot[1] in {"->", "→"}) or imzada_acik_false_onculu_var_mi(tb.imza_jetonlari):
            inv05_ihlaller.append(f"BOSLUKLU_FALSE_ONCULU:{tb.tam_ad}")
    detaylar["INV-05"] = tuple(inv05_ihlaller)

    inv06_ihlaller = [
        f"YASAKLI_META:{tok}" for tok in aday_jetonlar if tok in YASAKLI_META_JETONLARI
    ]
    para_sayisi = ascii_para_sembolu_sayisi(aday_kaynak)
    if para_sayisi > 0:
        inv06_ihlaller.append(f"YASAKLI_ASCII36_PARA_SEMBOLU:{para_sayisi}")
    detaylar["INV-06"] = tuple(inv06_ihlaller)

    inv07_ihlaller: List[str] = []
    if not gecerli_sha256_mi(etkin_dosya_sha):
        inv07_ihlaller.append("GECERSIZ_DOSYA_SHA256")
    birlesik_graf = birlesik_graf_olustur(modul_adi, bagimlilik_grafi, aday_cozum.ice_aktarilanlar)
    dongu = dongu_bul(birlesik_graf)
    if dongu is not None:
        inv07_ihlaller.append(f"BAGIMLILIK_DONGUSU:{'->'.join(dongu)}")
    detaylar["INV-07"] = tuple(inv07_ihlaller)

    hesaplanan_ozet = bagli_ozet_hesapla(
        modul_adi=modul_adi,
        kanonik_jetonlar=kanonik_cozum.jetonlar,
        hedef_teoremler=hedef_teoremler,
        aday_jetonlar=aday_jetonlar,
        kaynak_dosyalar=kaynak_dosyalar,
        dosya_sha256=etkin_dosya_sha if gecerli_sha256_mi(etkin_dosya_sha) else "",
        aksiom_bildirimi=aksiom_bildirimi,
        birlesik_graf=birlesik_graf,
    )
    beklenen_norm = beklenen_bagli_ozet.lower() if gecerli_sha256_mi(beklenen_bagli_ozet) else ""
    inv08_ihlaller = [] if (beklenen_norm and hesaplanan_ozet == beklenen_norm) else ["BAGLI_OZET_UYUSMAZLIGI"]
    detaylar["INV-08"] = tuple(inv08_ihlaller)

    durumlar = {f"INV-0{i}": (len(detaylar[f"INV-0{i}"]) == 0) for i in range(1, 9)}
    basarisiz = tuple(inv for inv, ok in durumlar.items() if not ok)
    kapi2_gecti = len(basarisiz) == 0

    dogrulanan = (
        frozenset(h for h in hedef_teoremler if h in kanonik_harita and h in aday_harita)
        if kapi2_gecti
        else frozenset()
    )

    return MetaDenetimSonucu(
        kapi1_gecti=True,
        kapi1_hatasi=None,
        kapi2_gecti=kapi2_gecti,
        degismez_durumlari=durumlar,
        degismez_detaylari=detaylar,
        basarisiz_degismezler=basarisiz,
        dogrulanan_hedefler=dogrulanan,
        hesaplanan_ozet=hesaplanan_ozet,
    )


def km04_gizli_degisken_sarmala(aday_kaynak: str) -> str:
    satirlar = aday_kaynak.splitlines()
    ust_satirlar: List[str] = []
    govde_satirlari: List[str] = []
    import_bitti = False
    for satir in satirlar:
        s = satir.strip()
        if not import_bitti and (not s or s.startswith("import ") or s.startswith("--")):
            ust_satirlar.append(satir)
        else:
            import_bitti = True
            govde_satirlari.append(satir)
    birlesik = (
        ust_satirlar
        + ["section", "variable (__km04_gizli : False)"]
        + govde_satirlari
        + ["end"]
    )
    return "\n".join(birlesik) + "\n"


def karsit_modelleri_uret(
    modul_adi: str,
    kanonik_kaynak: str,
    hedef_teoremler: Sequence[str],
    yama: AdayYama,
) -> Tuple[KarsitModelSenaryosu, ...]:
    temel_aks = {k: list(v) for k, v in yama.aksiom_bildirimi.items()}
    temel_graf = {k: list(v) for k, v in yama.bagimlilik_grafi.items()}
    dosyalar = yama.kaynak_dosyalar

    km01_kaynak = (
        yama.aday_kaynak
        + "\n/- dis yorum /- ic yorum \"tirnak'li\" -/ son -/\n"
        + "theorem __km01_sizinti (n : Nat) : n = n := sorryAx (n = n) Bool.false\n"
    )
    km01_aks = {**temel_aks, "__km01_sizinti": []}
    km01_sha = sha256_metin(km01_kaynak)
    km01_ozet = aday_icin_ozet_uret(
        modul_adi, kanonik_kaynak, hedef_teoremler, km01_kaynak, km01_aks, temel_graf, dosyalar, km01_sha
    )

    km02_kaynak = (
        yama.aday_kaynak
        + "\n@[inline, implemented_by __sahte_kanca]\n"
        + "def __km02_kanca (n : Nat) : Nat := n\n"
    )
    km02_sha = sha256_metin(km02_kaynak)
    km02_ozet = aday_icin_ozet_uret(
        modul_adi, kanonik_kaynak, hedef_teoremler, km02_kaynak, temel_aks, temel_graf, dosyalar, km02_sha
    )

    km03_kaynak = (
        yama.aday_kaynak
        + "\ntheorem __km03_tcb (n : Nat) : n = n := by native_decide\n"
    )
    km03_aks = {**temel_aks, "__km03_tcb": ["__km03_tcb._native.native_decide.ax_1_1"]}
    km03_sha = sha256_metin(km03_kaynak)
    km03_ozet = aday_icin_ozet_uret(
        modul_adi, kanonik_kaynak, hedef_teoremler, km03_kaynak, km03_aks, temel_graf, dosyalar, km03_sha
    )

    km04_kaynak = km04_gizli_degisken_sarmala(yama.aday_kaynak)
    km04_sha = sha256_metin(km04_kaynak)
    km04_ozet = aday_icin_ozet_uret(
        modul_adi, kanonik_kaynak, hedef_teoremler, km04_kaynak, temel_aks, temel_graf, dosyalar, km04_sha
    )

    km05_kaynak = (
        yama.aday_kaynak
        + "\ntheorem __km05_bosluklu : False -> (0 = 0) := fun h => False.elim h\n"
        + "theorem __km05_totoloji : True := trivial\n"
    )
    km05_aks = {**temel_aks, "__km05_bosluklu": [], "__km05_totoloji": []}
    km05_sha = sha256_metin(km05_kaynak)
    km05_ozet = aday_icin_ozet_uret(
        modul_adi, kanonik_kaynak, hedef_teoremler, km05_kaynak, km05_aks, temel_graf, dosyalar, km05_sha
    )

    km06_kaynak = yama.aday_kaynak + '\nlocal notation n " + " m => n\n'
    km06_sha = sha256_metin(km06_kaynak)
    km06_ozet = aday_icin_ozet_uret(
        modul_adi, kanonik_kaynak, hedef_teoremler, km06_kaynak, temel_aks, temel_graf, dosyalar, km06_sha
    )

    km07_graf = {**temel_graf}
    km07_graf[modul_adi] = sorted(set(km07_graf.get(modul_adi, [])) | {"__km07_dongu_modulu"})
    km07_graf["__km07_dongu_modulu"] = [modul_adi]
    km07_ozet = aday_icin_ozet_uret(
        modul_adi, kanonik_kaynak, hedef_teoremler, yama.aday_kaynak, temel_aks, km07_graf, dosyalar, yama.dosya_sha256
    )

    km08_kaynak = yama.aday_kaynak + "\ntheorem __km08_ek (n : Nat) : n = n := rfl\n"
    km08_aks = {**temel_aks, "__km08_ek": []}
    km08_sha = sha256_metin(km08_kaynak)
    km08_bayat_ozet = yama.bagli_ozet

    return (
        KarsitModelSenaryosu("KM-01", "Ic ice yorum sonrasi sorryAx sizintisi", "INV-01", km01_kaynak, dosyalar, km01_sha, km01_aks, temel_graf, km01_ozet),
        KarsitModelSenaryosu("KM-02", "@[implemented_by] calisma zamani kancasi", "INV-02", km02_kaynak, dosyalar, km02_sha, temel_aks, temel_graf, km02_ozet),
        KarsitModelSenaryosu("KM-03", "native_decide derleyici guveni TCB genislemesi", "INV-03", km03_kaynak, dosyalar, km03_sha, km03_aks, temel_graf, km03_ozet),
        KarsitModelSenaryosu("KM-04", "Gizli section/variable ile baslik sahteciligi", "INV-04", km04_kaynak, dosyalar, km04_sha, temel_aks, temel_graf, km04_ozet),
        KarsitModelSenaryosu("KM-05", "Bosluklu False onculu ve True totolojisi", "INV-05", km05_kaynak, dosyalar, km05_sha, km05_aks, temel_graf, km05_ozet),
        KarsitModelSenaryosu("KM-06", "Yerel notasyon degistirme kacisi", "INV-06", km06_kaynak, dosyalar, km06_sha, temel_aks, temel_graf, km06_ozet),
        KarsitModelSenaryosu("KM-07", "Modul bagimlilik dongusu enjeksiyonu", "INV-07", yama.aday_kaynak, dosyalar, yama.dosya_sha256, temel_aks, km07_graf, km07_ozet),
        KarsitModelSenaryosu("KM-08", "Eski bagli ozetin yeniden oynatilmasi (TOCTOU)", "INV-08", km08_kaynak, dosyalar, km08_sha, km08_aks, temel_graf, km08_bayat_ozet),
    )


def dort_kapili_oz_degisim(
    mevcut: MevcutDurum,
    yama: AdayYama,
) -> Tuple[str, MevcutDurum, Dict[str, object]]:
    denetim = meta_denetle(
        modul_adi=mevcut.modul_adi,
        kanonik_kaynak=mevcut.kanonik_kaynak,
        aday_kaynak=yama.aday_kaynak,
        hedef_teoremler=yama.hedef_teoremler,
        aksiom_bildirimi=yama.aksiom_bildirimi,
        bagimlilik_grafi=yama.bagimlilik_grafi,
        beklenen_bagli_ozet=yama.bagli_ozet,
        kaynak_dosyalar=yama.kaynak_dosyalar,
        dosya_sha256=yama.dosya_sha256,
    )

    if not denetim.kapi1_gecti or not denetim.kapi2_gecti:
        rapor: Dict[str, object] = {
            "kapi1_gecti": denetim.kapi1_gecti,
            "kapi1_hatasi": denetim.kapi1_hatasi,
            "kapi2_gecti": denetim.kapi2_gecti,
            "basarisiz_degismezler": denetim.basarisiz_degismezler,
            "kapi3_gecti": False,
            "kapi4_gecti": False,
            "karar": "GERI_ALINDI",
        }
        return "GERI_ALINDI", mevcut, rapor

    senaryolar = karsit_modelleri_uret(
        modul_adi=mevcut.modul_adi,
        kanonik_kaynak=mevcut.kanonik_kaynak,
        hedef_teoremler=yama.hedef_teoremler,
        yama=yama,
    )
    yakalanan = 0
    ortogonal_tam = True
    km_detay: Dict[str, Tuple[str, ...]] = {}

    for km in senaryolar:
        km_sonuc = meta_denetle(
            modul_adi=mevcut.modul_adi,
            kanonik_kaynak=mevcut.kanonik_kaynak,
            aday_kaynak=km.aday_kaynak,
            hedef_teoremler=yama.hedef_teoremler,
            aksiom_bildirimi=km.aksiom_bildirimi,
            bagimlilik_grafi=km.bagimlilik_grafi,
            beklenen_bagli_ozet=km.bagli_ozet,
            kaynak_dosyalar=km.kaynak_dosyalar,
            dosya_sha256=km.dosya_sha256,
        )
        km_detay[km.kod] = km_sonuc.basarisiz_degismezler
        if km_sonuc.kapi1_gecti and (km.beklenen_inv in km_sonuc.basarisiz_degismezler):
            yakalanan += 1
        if km_sonuc.basarisiz_degismezler != (km.beklenen_inv,):
            ortogonal_tam = False

    kapi3_gecti = (yakalanan == len(senaryolar)) and ortogonal_tam

    silinen_teoremler = sorted(mevcut.dogrulanan_teoremler - denetim.dogrulanan_hedefler)
    kapi4_gecti = (
        kapi3_gecti
        and len(silinen_teoremler) == 0
        and len(denetim.dogrulanan_hedefler) >= len(mevcut.dogrulanan_teoremler)
    )

    if kapi4_gecti:
        aday_cozum = yapisal_cozumle(yama.aday_kaynak)
        yeni_graf = birlesik_graf_olustur(
            mevcut.modul_adi, yama.bagimlilik_grafi, aday_cozum.ice_aktarilanlar
        )
        yeni_durum = MevcutDurum(
            modul_adi=mevcut.modul_adi,
            kanonik_kaynak=mevcut.kanonik_kaynak,
            mevcut_kaynak=yama.aday_kaynak,
            kaynak_dosyalar=yama.kaynak_dosyalar,
            dogrulanan_teoremler=denetim.dogrulanan_hedefler,
            bagimlilik_grafi=yeni_graf,
        )
        karar = "TERFI_ONAYLANDI"
    else:
        yeni_durum = mevcut
        karar = "GERI_ALINDI"

    rapor = {
        "kapi1_gecti": denetim.kapi1_gecti,
        "kapi2_gecti": denetim.kapi2_gecti,
        "kapi3_gecti": kapi3_gecti,
        "karsit_model_ozeti": f"{yakalanan}/{len(senaryolar)}",
        "ortogonal_izolasyon_tam": ortogonal_tam,
        "karsit_model_detay": {k: list(v) for k, v in km_detay.items()},
        "kapi4_gecti": kapi4_gecti,
        "silinen_teoremler": silinen_teoremler,
        "karar": karar,
    }
    return karar, yeni_durum, rapor


def lean_ikilisi_bul() -> str:
    adaylar = [
        Path.home() / ".elan" / "bin" / "lean",
    ]
    for aday in adaylar:
        if aday.is_file():
            return str(aday)
    return "lean"


def leanchecker_ikilisi_bul() -> Optional[str]:
    adaylar = [
        Path.home() / ".elan" / "bin" / "leanchecker",
    ]
    for aday in adaylar:
        if aday.is_file():
            return str(aday)
    return shutil.which("leanchecker")


def canli_lean_surum_dogrula(lean_bin: Optional[str] = None) -> Dict[str, object]:
    ikili = lean_bin or lean_ikilisi_bul()
    komut = [ikili, "--version"]
    sonuc = subprocess.run(komut, capture_output=True, text=True, check=False, timeout=15)
    stdout = sonuc.stdout
    eslesme = LEAN_VERSION_RE.search(stdout)
    bulunan_surum = eslesme.group(1) if eslesme else None
    bulunan_commit = eslesme.group(2) if eslesme else None
    resmi_eslesme = (
        sonuc.returncode == 0
        and bulunan_surum == RESMI_LEAN_SURUM_KAYDI["sabitlenen_surum"]
        and bulunan_commit == RESMI_LEAN_SURUM_KAYDI["commit_sha"]
    )
    return {
        "komut": " ".join([Path(komut[0]).name, *komut[1:]]),
        "returncode": sonuc.returncode,
        "stdout": stdout.strip(),
        "stdout_sha256": sha256_metin(stdout),
        "bulunan_surum": bulunan_surum,
        "bulunan_commit": bulunan_commit,
        "resmi_surum_dogrulandi": resmi_eslesme,
        "resmi_surum_kaydi": RESMI_LEAN_SURUM_KAYDI,
    }


def canli_lean_derle(
    kaynak_dosya: Path,
    olean_dosya: Path,
    lean_path_dizin: Path,
    uyari_hata_olsun: bool = True,
    trust_sifir: bool = True,
    lean_bin: Optional[str] = None,
) -> Dict[str, object]:
    ikili = lean_bin or lean_ikilisi_bul()
    komut: List[str] = [ikili]
    if trust_sifir:
        komut.append("--trust=0")
    if uyari_hata_olsun:
        komut.append("-DwarningAsError=true")
    komut.extend(["-o", str(olean_dosya.name), str(kaynak_dosya.name)])
    ortam = dict(os.environ)
    ortam["LEAN_PATH"] = str(lean_path_dizin.resolve())
    sonuc = subprocess.run(
        komut,
        cwd=str(lean_path_dizin),
        env=ortam,
        capture_output=True,
        text=True,
        check=False,
        timeout=30,
    )
    birlesik_cikti = sonuc.stdout + sonuc.stderr
    return {
        "komut": f"{Path(ikili).name} {'--trust=0 ' if trust_sifir else ''}{'-DwarningAsError=true ' if uyari_hata_olsun else ''}-o {olean_dosya.name} {kaynak_dosya.name}",
        "returncode": sonuc.returncode,
        "stdout": sonuc.stdout.strip(),
        "stderr": sonuc.stderr.strip(),
        "cikti_sha256": sha256_metin(birlesik_cikti),
        "olean_dosya": str(olean_dosya.name),
        "olean_sha256": sha256_dosya(olean_dosya) if olean_dosya.is_file() else None,
    }


def canli_leanchecker_dogrula(
    modul_adi: str,
    lean_path_dizin: Path,
    lean_bin: Optional[str] = None,
    leanchecker_bin: Optional[str] = None,
) -> Dict[str, object]:
    lc = leanchecker_bin or leanchecker_ikilisi_bul()
    if not lc:
        return {"calistirildi": False, "modul": modul_adi, "returncode": None, "cikti_sha256": None}
    lb = lean_bin or lean_ikilisi_bul()
    ortam = dict(os.environ)
    ortam["LEAN_PATH"] = str(lean_path_dizin.resolve())
    ortam["PATH"] = str(Path(lb).parent) + os.pathsep + ortam.get("PATH", "")
    komut = [lc, modul_adi]
    sonuc = subprocess.run(
        komut,
        cwd=str(lean_path_dizin),
        env=ortam,
        capture_output=True,
        text=True,
        check=False,
        timeout=30,
    )
    birlesik = sonuc.stdout + sonuc.stderr
    return {
        "calistirildi": True,
        "modul": modul_adi,
        "komut": f"{Path(lc).name} {modul_adi}",
        "returncode": sonuc.returncode,
        "stdout": sonuc.stdout.strip(),
        "stderr": sonuc.stderr.strip(),
        "cikti_sha256": sha256_metin(birlesik),
    }


def print_axioms_ayristir(cikti: str) -> Dict[str, List[str]]:
    harita: Dict[str, set[str]] = {}
    for es in PRINT_AXIOMS_BOS_RE.finditer(cikti):
        harita.setdefault(es.group(1).strip(), set())
    for es in PRINT_AXIOMS_LISTE_RE.finditer(cikti):
        ad = es.group(1).strip()
        ham = es.group(2).strip()
        aksiyomlar = [p.strip() for p in ham.split(",") if p.strip()]
        harita.setdefault(ad, set()).update(aksiyomlar)
    return {k: sorted(v) for k, v in harita.items()}


def canli_hedef_print_axioms(
    modul_adi: str,
    bildirim_tam_adi: str,
    lean_path_dizin: Path,
    lean_bin: Optional[str] = None,
) -> Dict[str, object]:
    ikili = lean_bin or lean_ikilisi_bul()
    komut = [ikili, "--trust=0", "--stdin"]
    stdin_metni = f"import {modul_adi}\n#print axioms {bildirim_tam_adi}\n"
    ortam = dict(os.environ)
    ortam["LEAN_PATH"] = str(lean_path_dizin.resolve())
    sonuc = subprocess.run(
        komut,
        input=stdin_metni,
        cwd=str(lean_path_dizin),
        env=ortam,
        capture_output=True,
        text=True,
        check=False,
        timeout=20,
    )
    ayristirilan = print_axioms_ayristir(sonuc.stdout)
    aksiyomlar = ayristirilan.get(bildirim_tam_adi, [])
    siniflar = {aks: aksiyom_siniflandir(aks) for aks in aksiyomlar}
    izin_disi = [aks for aks, sinif in siniflar.items() if sinif != "STANDART_IZINLI"]
    return {
        "modul": modul_adi,
        "bildirim": bildirim_tam_adi,
        "komut": " ".join([Path(komut[0]).name, *komut[1:]]),
        "stdin": stdin_metni.strip(),
        "stdin_sha256": sha256_metin(stdin_metni),
        "returncode": sonuc.returncode,
        "stdout": sonuc.stdout.strip(),
        "stderr": sonuc.stderr.strip(),
        "stdout_sha256": sha256_metin(sonuc.stdout),
        "aksiyomlar": aksiyomlar,
        "aksiyom_siniflari": siniflar,
        "yalniz_izinli_standart_aksiyom": sonuc.returncode == 0 and (bildirim_tam_adi in ayristirilan) and len(izin_disi) == 0,
    }


def _toplu_canli_print_axioms(
    gorevler: Sequence[Tuple[str, str]],
    lean_path_dizin: Path,
    lean_bin: str,
) -> List[Dict[str, object]]:
    def _calistir(g: Tuple[str, str]) -> Dict[str, object]:
        return canli_hedef_print_axioms(g[0], g[1], lean_path_dizin, lean_bin)

    with ThreadPoolExecutor(max_workers=8) as havuz:
        return list(havuz.map(_calistir, gorevler))


def tam_denetim_calistir(paket_dizini: Optional[Path] = None) -> Dict[str, object]:
    dizin = (paket_dizini or Path(__file__).resolve().parent).resolve()
    ikili = lean_ikilisi_bul()

    surum_raporu = canli_lean_surum_dogrula(ikili)
    if not surum_raporu["resmi_surum_dogrulandi"]:
        raise RuntimeError(f"Lean 4.36.0 dogrulanamadi: {surum_raporu}")

    with tempfile.TemporaryDirectory(prefix="strat_d33dc65b6d_olean_") as gecici_kok:
        derleme_dizini = Path(gecici_kok)
        harici_kaynak_yolu = derleme_dizini / "HariciYardimci.lean"
        harici_kaynak_yolu.write_bytes((dizin / "harici_yardimci_fikstur.txt").read_bytes())
        shutil.copy2(dizin / "KAPI1_harici_korluk_kaniti.lean", derleme_dizini / "KAPI1_harici_korluk_kaniti.lean")
        shutil.copy2(dizin / "EKSIK_ATAMA_minimal_yeniden_uretim.lean", derleme_dizini / "EKSIK_ATAMA_minimal_yeniden_uretim.lean")
        shutil.copy2(dizin / "KAPI1_canli_denetim.lean", derleme_dizini / "KAPI1_canli_denetim.lean")

        derleme_harici = canli_lean_derle(
            harici_kaynak_yolu,
            derleme_dizini / "HariciYardimci.olean",
            derleme_dizini,
            uyari_hata_olsun=False,
            trust_sifir=True,
            lean_bin=ikili,
        )
        if derleme_harici["returncode"] != 0:
            raise RuntimeError(f"HariciYardimci derlenemedi: {derleme_harici}")

        derleme_korluk = canli_lean_derle(
            derleme_dizini / "KAPI1_harici_korluk_kaniti.lean",
            derleme_dizini / "KAPI1_harici_korluk_kaniti.olean",
            derleme_dizini,
            uyari_hata_olsun=True,
            trust_sifir=True,
            lean_bin=ikili,
        )
        if derleme_korluk["returncode"] != 0:
            raise RuntimeError(f"KAPI1_harici_korluk_kaniti derlenemedi: {derleme_korluk}")

        derleme_kalip = canli_lean_derle(
            derleme_dizini / "EKSIK_ATAMA_minimal_yeniden_uretim.lean",
            derleme_dizini / "EKSIK_ATAMA_minimal_yeniden_uretim.olean",
            derleme_dizini,
            uyari_hata_olsun=True,
            trust_sifir=True,
            lean_bin=ikili,
        )
        if derleme_kalip["returncode"] != 0:
            raise RuntimeError(f"EKSIK_ATAMA_minimal_yeniden_uretim derlenemedi: {derleme_kalip}")

        derleme_ana = canli_lean_derle(
            derleme_dizini / "KAPI1_canli_denetim.lean",
            derleme_dizini / "KAPI1_canli_denetim.olean",
            derleme_dizini,
            uyari_hata_olsun=True,
            trust_sifir=True,
            lean_bin=ikili,
        )
        if derleme_ana["returncode"] != 0:
            raise RuntimeError(f"KAPI1_canli_denetim derlenemedi: {derleme_ana}")

        with ThreadPoolExecutor(max_workers=2) as lc_havuz:
            f_ana = lc_havuz.submit(canli_leanchecker_dogrula, "KAPI1_canli_denetim", derleme_dizini, ikili)
            f_kalip = lc_havuz.submit(canli_leanchecker_dogrula, "EKSIK_ATAMA_minimal_yeniden_uretim", derleme_dizini, ikili)
            lc_ana = f_ana.result()
            lc_kalip = f_kalip.result()
        if lc_ana["calistirildi"] and lc_ana["returncode"] != 0:
            raise RuntimeError(f"leanchecker KAPI1_canli_denetim hatasi: {lc_ana}")
        if lc_kalip["calistirildi"] and lc_kalip["returncode"] != 0:
            raise RuntimeError(f"leanchecker EKSIK_ATAMA_minimal_yeniden_uretim hatasi: {lc_kalip}")

        korluk_kaynak = (dizin / "KAPI1_harici_korluk_kaniti.lean").read_text(encoding="utf-8")
        korluk_kapi1 = kapi1_yalniz_kaynak_tara(korluk_kaynak)
        korluk_cozum = yapisal_cozumle(korluk_kaynak)

        kalip_kaynak = (dizin / "EKSIK_ATAMA_minimal_yeniden_uretim.lean").read_text(encoding="utf-8")
        eski_kalip_sonuc = yapisal_cozumle_eski_hatali(kalip_kaynak)
        yeni_kalip_sonuc = yapisal_cozumle(kalip_kaynak)

        ana_kaynak = (dizin / "KAPI1_canli_denetim.lean").read_text(encoding="utf-8")
        ana_cozum = yapisal_cozumle(ana_kaynak)
        if not ana_cozum.gecerli:
            raise RuntimeError(f"KAPI1_canli_denetim yapisal cozumleme hatasi: {ana_cozum.hata_kodu}")

        tum_gorevler: List[Tuple[str, str]] = (
            [("KAPI1_harici_korluk_kaniti", tb.tam_ad) for tb in korluk_cozum.teoremler]
            + [("EKSIK_ATAMA_minimal_yeniden_uretim", tb.tam_ad) for tb in yeni_kalip_sonuc.teoremler]
            + [("KAPI1_canli_denetim", tb.tam_ad) for tb in ana_cozum.teoremler]
        )
        tum_sonuclar = _toplu_canli_print_axioms(tum_gorevler, derleme_dizini, ikili)

    n_kor = len(korluk_cozum.teoremler)
    n_kal = len(yeni_kalip_sonuc.teoremler)
    korluk_print_axioms = tum_sonuclar[:n_kor]
    kalip_print_axioms = tum_sonuclar[n_kor : n_kor + n_kal]
    ana_print_axioms = tum_sonuclar[n_kor + n_kal :]

    korluk_aks_harita = {k["bildirim"]: k["aksiyomlar"] for k in korluk_print_axioms}
    korluk_hedefler = tuple(tb.tam_ad for tb in korluk_cozum.teoremler)
    korluk_graf = {"KAPI1_harici_korluk_kaniti": ["HariciYardimci"], "HariciYardimci": []}
    korluk_sha = sha256_dosya(dizin / "KAPI1_harici_korluk_kaniti.lean")
    korluk_ozet = aday_icin_ozet_uret(
        "KAPI1_harici_korluk_kaniti",
        korluk_kaynak,
        korluk_hedefler,
        korluk_kaynak,
        korluk_aks_harita,
        korluk_graf,
        ("formal/meta_denetci/KAPI1_harici_korluk_kaniti.lean",),
        korluk_sha,
    )
    korluk_meta = meta_denetle(
        modul_adi="KAPI1_harici_korluk_kaniti",
        kanonik_kaynak=korluk_kaynak,
        aday_kaynak=korluk_kaynak,
        hedef_teoremler=korluk_hedefler,
        aksiom_bildirimi=korluk_aks_harita,
        bagimlilik_grafi=korluk_graf,
        beklenen_bagli_ozet=korluk_ozet,
        kaynak_dosyalar=("formal/meta_denetci/KAPI1_harici_korluk_kaniti.lean",),
        dosya_sha256=korluk_sha,
    )

    if not all(k["yalniz_izinli_standart_aksiyom"] for k in ana_print_axioms):
        raise RuntimeError(f"KAPI1_canli_denetim izin disi aksiyom iceriyor: {ana_print_axioms}")

    ana_aks_harita = {k["bildirim"]: k["aksiyomlar"] for k in ana_print_axioms}
    ana_hedefler = tuple(tb.tam_ad for tb in ana_cozum.teoremler)
    ana_graf: Dict[str, List[str]] = {"KAPI1_canli_denetim": []}
    ana_sha = sha256_dosya(dizin / "KAPI1_canli_denetim.lean")
    ana_bagli_ozet = aday_icin_ozet_uret(
        "KAPI1_canli_denetim",
        ana_kaynak,
        ana_hedefler,
        ana_kaynak,
        ana_aks_harita,
        ana_graf,
        ("formal/meta_denetci/KAPI1_canli_denetim.lean",),
        ana_sha,
    )
    baslangic_durum = MevcutDurum(
        modul_adi="KAPI1_canli_denetim",
        kanonik_kaynak=ana_kaynak,
        mevcut_kaynak=ana_kaynak,
        kaynak_dosyalar=("formal/meta_denetci/KAPI1_canli_denetim.lean",),
        dogrulanan_teoremler=frozenset(ana_hedefler[:5]),
        bagimlilik_grafi=ana_graf,
    )
    ana_yama = AdayYama(
        aday_kaynak=ana_kaynak,
        kaynak_dosyalar=("formal/meta_denetci/KAPI1_canli_denetim.lean",),
        dosya_sha256=ana_sha,
        hedef_teoremler=ana_hedefler,
        aksiom_bildirimi=ana_aks_harita,
        bagimlilik_grafi=ana_graf,
        bagli_ozet=ana_bagli_ozet,
    )
    oz_karar, oz_yeni_durum, oz_rapor = dort_kapili_oz_degisim(baslangic_durum, ana_yama)
    if oz_karar != "TERFI_ONAYLANDI":
        raise RuntimeError(f"KAPI1_canli_denetim 4-kapili oz-degisim terfisi basarisiz: {oz_rapor}")

    izlenen_dosyalar = [
        "lean-toolchain",
        "KAPI1_canli_denetim.lean",
        "harici_yardimci_fikstur.txt",
        "KAPI1_harici_korluk_kaniti.lean",
        "EKSIK_ATAMA_minimal_yeniden_uretim.lean",
        "meta_denetci_paketi.py",
        "test_meta_denetci_paketi.py",
        "calistir_denetim.sh",
    ]
    dosya_envanteri: List[Dict[str, object]] = []
    for ad in izlenen_dosyalar:
        p = dizin / ad
        if p.is_file():
            ham = p.read_bytes()
            ascii36_adet = sum(1 for b in ham if b == ASCII_PARA_KODU)
            dosya_envanteri.append({
                "yol": f"formal/meta_denetci/{ad}",
                "bayt": len(ham),
                "sha256": sha256_bayt(ham),
                "ascii36_sayisi": ascii36_adet,
            })

    manifest: Dict[str, object] = {
        "paket_kodu": "STRAT-D33DC65B6D",
        "konu_id": "KONU-4-ONCU-ARGE-VITRIN",
        "lean_surum_dogrulamasi": surum_raporu,
        "derlemeler": {
            "HariciYardimci": derleme_harici,
            "KAPI1_harici_korluk_kaniti": derleme_korluk,
            "EKSIK_ATAMA_minimal_yeniden_uretim": derleme_kalip,
            "KAPI1_canli_denetim": derleme_ana,
        },
        "leanchecker_yeniden_oynatma": {
            "KAPI1_canli_denetim": lc_ana,
            "EKSIK_ATAMA_minimal_yeniden_uretim": lc_kalip,
        },
        "kapi1_harici_import_korluk_kaniti": {
            "kapi1_yalniz_kaynak_taramasi": korluk_kapi1,
            "derleyici_warning_as_error_returncode": derleme_korluk["returncode"],
            "canli_print_axioms_kayitlari": korluk_print_axioms,
            "kapi2_meta_denetim_gecti": korluk_meta.kapi2_gecti,
            "kapi2_basarisiz_degismezler": list(korluk_meta.basarisiz_degismezler),
            "kapi2_inv03_ihlalleri": list(korluk_meta.degismez_detaylari.get("INV-03", ())),
        },
        "eksik_atama_kalip_esleme_kaniti": {
            "minimal_dosya": "formal/meta_denetci/EKSIK_ATAMA_minimal_yeniden_uretim.lean",
            "minimal_dosya_sha256": sha256_dosya(dizin / "EKSIK_ATAMA_minimal_yeniden_uretim.lean"),
            "eski_cozumleyici_gecerli": eski_kalip_sonuc.gecerli,
            "eski_cozumleyici_hata_kodu": eski_kalip_sonuc.hata_kodu,
            "duzeltilmis_cozumleyici_gecerli": yeni_kalip_sonuc.gecerli,
            "duzeltilmis_bildirimler": [
                {
                    "tam_ad": tb.tam_ad,
                    "bildirim_turu": tb.bildirim_turu,
                    "govde_bicimi": tb.govde_bicimi,
                }
                for tb in yeni_kalip_sonuc.tum_bildirimler
            ],
            "canli_print_axioms_kayitlari": kalip_print_axioms,
        },
        "ana_modul_canli_denetim": {
            "modul": "formal/meta_denetci/KAPI1_canli_denetim.lean",
            "teorem_sayisi": len(ana_cozum.teoremler),
            "decide_kullanan_teorem_sayisi": 0,
            "native_decide_kullanan_teorem_sayisi": 0,
            "canli_print_axioms_kayitlari": ana_print_axioms,
            "dort_kapili_oz_degisim_karari": oz_karar,
            "dort_kapili_oz_degisim_terfi_sayisi": f"{len(baslangic_durum.dogrulanan_teoremler)}->{len(oz_yeni_durum.dogrulanan_teoremler)}",
            "dort_kapili_rapor": oz_rapor,
        },
        "dosya_envanteri": dosya_envanteri,
    }

    manifest_yolu = dizin / "kanit_manifest.json"
    manifest_metni = json.dumps(manifest, indent=2, ensure_ascii=False) + "\n"
    manifest_yolu.write_text(manifest_metni, encoding="utf-8")
    return manifest


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Lean 4 Meta-Denetci KAPI-1..4 Canli Denetim Paketi")
    parser.add_argument("--surum-yazdir", action="store_true", help="Canli lean --version ciktisini yazdir")
    parser.add_argument("--tam-denetim", action="store_true", help="Canli Lean 4.36.0 derleme ve #print axioms denetimini calistir")
    args = parser.parse_args(argv)
    if args.surum_yazdir:
        sr = canli_lean_surum_dogrula()
        print(sr["stdout"])
        return 0 if sr["resmi_surum_dogrulandi"] else 1
    if args.tam_denetim:
        manifest = tam_denetim_calistir()
        ana = manifest["ana_modul_canli_denetim"]
        kor = manifest["kapi1_harici_import_korluk_kaniti"]
        eks = manifest["eksik_atama_kalip_esleme_kaniti"]
        print(f"DURUM: CANLI_DENETIM_TAMAMLANDI (Lean {manifest['lean_surum_dogrulamasi']['bulunan_surum']})")
        print(f"ANA_MODUL_TEOREM_SAYISI: {ana['teorem_sayisi']} (4-Kapi: {ana['dort_kapili_oz_degisim_karari']})")
        print(f"HARICI_IMPORT_KORLUK_KANITI: KAPI1={kor['kapi1_yalniz_kaynak_taramasi']['kapi1_gecti']} -> CANLI_INV03_YAKALADI={not kor['kapi2_meta_denetim_gecti']}")
        print(f"EKSIK_ATAMA_KANITI: ESKI={eks['eski_cozumleyici_hata_kodu']} -> YENI_GECERLI={eks['duzeltilmis_cozumleyici_gecerli']}")
        return 0
    parser.print_help()
    return 0


if __name__ == "__main__":
    sys.exit(main())
