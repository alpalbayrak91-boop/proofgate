-- SPDX-License-Identifier: MIT
/-!
# KAPI1_canli_denetim
Paket: STRAT-D33DC65B6D | Konu: KONU-4-ONCU-ARGE-VITRIN
Lean Surumu: Lean 4.36.0 (commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)

Bu modul daha once yalniz metin raporlarinda (RAPORDA_KALDI) bulunan uc bileseni
saf Init uzerinde tek bir derlenmis ve kanitlanmis pakette birlestirir:
1. Lean 4 Yorum/Dizge Temizleyici durum makinesi (ic ice blok yorum derinligi, satir
   sayisi korunumu ve acik kalan yorum/dizge reddi).
2. Kalip esleme (`| kalip => ...`) bildirimlerindeki `EKSIK_ATAMA` yanlis-pozitif
   hatasinin kapatilmasi ve kalip esleme bicimli evrensel tumevarim teoremleri.
3. INV-01..07 (+ INV-08) Meta-Denetci saglamligi (CE-MD-1..3 karsi-ornek kapatimlari
   ve KAPI-1 yerel kaynak taramasinin harici import aksiyomlarina korlugu teoremi)
   ile 4-Kapili Oz-Degisim Dogrulayici (atomik geri-alma ve cok-adimli teorem korunumu).

Not: Hicbir teoremde `decide` veya `native_decide` sayisal kontrolu kullanilmamistir;
tum teoremler yapisal esitlik ve tumevarim ile kanitlanmistir.
-/

namespace AlpLab.MetaDenetci

/-! ## 1. Lean 4 Yorum ve Dizge Temizleyici Durum Makinesi -/

inductive LexDurum where
  | kod : LexDurum
  | satirYorumu : LexDurum
  | blokYorumu : Nat → LexDurum
  | dizgeIci : Bool → LexDurum
  | hataFazlaKapanis : LexDurum
  deriving DecidableEq, Repr

inductive LexOlay where
  | normalKarakter : LexOlay
  | yeniSatir : LexOlay
  | satirYorumAc : LexOlay
  | blokYorumAc : LexOlay
  | blokYorumKapat : LexOlay
  | ciftTirnak : LexOlay
  | tersEgikCizgi : LexOlay
  deriving DecidableEq, Repr

def lexAdim (d : LexDurum) (o : LexOlay) : LexDurum :=
  match d with
  | .hataFazlaKapanis => .hataFazlaKapanis
  | .kod =>
    match o with
    | .satirYorumAc => .satirYorumu
    | .blokYorumAc => .blokYorumu 1
    | .blokYorumKapat => .hataFazlaKapanis
    | .ciftTirnak => .dizgeIci Bool.false
    | _ => .kod
  | .satirYorumu =>
    match o with
    | .yeniSatir => .kod
    | _ => .satirYorumu
  | .blokYorumu derinlik =>
    match derinlik with
    | 0 => .kod
    | k + 1 =>
      match o with
      | .blokYorumAc => .blokYorumu (k + 2)
      | .blokYorumKapat =>
        match k with
        | 0 => .kod
        | m + 1 => .blokYorumu (m + 1)
      | _ => .blokYorumu (k + 1)
  | .dizgeIci kacis =>
    if kacis then
      .dizgeIci Bool.false
    else
      match o with
      | .tersEgikCizgi => .dizgeIci Bool.true
      | .ciftTirnak => .kod
      | _ => .dizgeIci Bool.false

def lexCalistir (baslangic : LexDurum) (olaylar : List LexOlay) : LexDurum :=
  olaylar.foldl lexAdim baslangic

def kabulDurumu (d : LexDurum) : Bool :=
  match d with
  | .kod => Bool.true
  | _ => Bool.false

def olayYeniSatirSayisi (o : LexOlay) : Nat :=
  match o with
  | .yeniSatir => 1
  | _ => 0

def girdiYeniSatirToplami : List LexOlay → Nat
  | [] => 0
  | o :: kalan => olayYeniSatirSayisi o + girdiYeniSatirToplami kalan

def temizCiktiYeniSatirToplami : LexDurum → List LexOlay → Nat
  | _, [] => 0
  | d, o :: kalan => olayYeniSatirSayisi o + temizCiktiYeniSatirToplami (lexAdim d o) kalan

theorem ic_ice_blok_yorum_erken_kapanmaz (m : Nat) :
    lexAdim (.blokYorumu (m + 2)) .blokYorumKapat = .blokYorumu (m + 1) :=
  rfl

theorem ic_ice_blok_yorum_kod_durumuna_donmez (m : Nat) :
    kabulDurumu (lexAdim (.blokYorumu (m + 2)) .blokYorumKapat) = Bool.false :=
  rfl

theorem acik_kalan_yorum_ve_dizge_reddedilir (k : Nat) (kacis : Bool) :
    kabulDurumu (.blokYorumu (k + 1)) = Bool.false ∧
    kabulDurumu (.dizgeIci kacis) = Bool.false :=
  ⟨rfl, rfl⟩

theorem fazla_kapanis_kalici_hata : ∀ (olaylar : List LexOlay),
    lexCalistir .hataFazlaKapanis olaylar = .hataFazlaKapanis
  | [] => rfl
  | _ :: kalan => fazla_kapanis_kalici_hata kalan

theorem temizleyici_satir_sayisi_korunumu : ∀ (olaylar : List LexOlay) (d : LexDurum),
    temizCiktiYeniSatirToplami d olaylar = girdiYeniSatirToplami olaylar
  | [], _ => rfl
  | o :: kalan, d =>
    congrArg (fun x => olayYeniSatirSayisi o + x) (temizleyici_satir_sayisi_korunumu kalan (lexAdim d o))

/-! ## 2. Kalip Esleme Bildirim Cozumleyici ve EKSIK_ATAMA Duzeltmesi -/

inductive BildirimGovdeBicimi where
  | atamaOperatoru : BildirimGovdeBicimi
  | kalipEslemeKollari : Nat → BildirimGovdeBicimi
  | govdeBulunamadi : BildirimGovdeBicimi
  deriving DecidableEq, Repr

inductive CozumlemeKarari where
  | gecerli : CozumlemeKarari
  | eksikAtamaHatasi : CozumlemeKarari
  deriving DecidableEq, Repr

def eskiYalnizAtamaCozumle (b : BildirimGovdeBicimi) : CozumlemeKarari :=
  match b with
  | .atamaOperatoru => .gecerli
  | _ => .eksikAtamaHatasi

def duzeltilmisKalipDestekliCozumle (b : BildirimGovdeBicimi) : CozumlemeKarari :=
  match b with
  | .atamaOperatoru => .gecerli
  | .kalipEslemeKollari (Nat.succ _) => .gecerli
  | .kalipEslemeKollari 0 => .eksikAtamaHatasi
  | .govdeBulunamadi => .eksikAtamaHatasi

theorem kalip_esleme_eksik_atama_hatasi_duzeltildi (kolEksiBir : Nat) :
    eskiYalnizAtamaCozumle (.kalipEslemeKollari (kolEksiBir + 1)) = .eksikAtamaHatasi ∧
    duzeltilmisKalipDestekliCozumle (.kalipEslemeKollari (kolEksiBir + 1)) = .gecerli :=
  ⟨rfl, rfl⟩

theorem gercek_govdesiz_bildirim_reddedilir :
    duzeltilmisKalipDestekliCozumle (.kalipEslemeKollari 0) = .eksikAtamaHatasi ∧
    duzeltilmisKalipDestekliCozumle .govdeBulunamadi = .eksikAtamaHatasi :=
  ⟨rfl, rfl⟩

theorem kalip_sag_sifir_toplam : ∀ n : Nat, n + 0 = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (kalip_sag_sifir_toplam n)

theorem kalip_liste_ekle_uzunluk : ∀ (xs ys : List Nat),
    (xs ++ ys).length = xs.length + ys.length
  | [], _ => by
    simp
  | _ :: xs, ys => by
    simp [List.cons_append, kalip_liste_ekle_uzunluk xs ys, Nat.succ_add]

/-! ## 3. INV-01..08 Meta-Denetci, CE-MD-1..3 Kapatimi ve KAPI-1 Harici Korluk Kaniti -/

inductive AksiyomTuru where
  | standartIzinli : AksiyomTuru
  | delikSorryAx : AksiyomTuru
  | derleyiciGuveni : AksiyomTuru
  | yetkisizOzel : AksiyomTuru
  deriving DecidableEq, Repr

def izinliAksiyomMu (a : AksiyomTuru) : Bool :=
  match a with
  | .standartIzinli => Bool.true
  | _ => Bool.false

structure MetaDenetimKaydi where
  yerelDelikSayisi : Nat
  kaynakSayisi : Nat
  bosKaynakVar : Bool
  mukerrerKaynakVar : Bool
  guvensizKancaSayisi : Nat
  canliAksiyomlar : List AksiyomTuru
  baslikKorundu : Bool
  bosluksuzOnerme : Bool
  yasakliMetaSayisi : Nat
  ascii36Sayisi : Nat
  sha256Uzunluk64VeHex : Bool
  bagimlilikDongusuz : Bool
  bagliOzetEsit : Bool
  deriving DecidableEq, Repr

def inv01Gecti (k : MetaDenetimKaydi) : Bool :=
  k.yerelDelikSayisi == 0

def inv02Gecti (k : MetaDenetimKaydi) : Bool :=
  (Nat.ble 1 k.kaynakSayisi) && (!k.bosKaynakVar) && (!k.mukerrerKaynakVar) && (k.guvensizKancaSayisi == 0)

def inv03Gecti (k : MetaDenetimKaydi) : Bool :=
  k.canliAksiyomlar.all izinliAksiyomMu

def inv04Gecti (k : MetaDenetimKaydi) : Bool :=
  k.baslikKorundu

def inv05Gecti (k : MetaDenetimKaydi) : Bool :=
  k.bosluksuzOnerme

def inv06Gecti (k : MetaDenetimKaydi) : Bool :=
  (k.yasakliMetaSayisi == 0) && (k.ascii36Sayisi == 0)

def inv07Gecti (k : MetaDenetimKaydi) : Bool :=
  k.sha256Uzunluk64VeHex && k.bagimlilikDongusuz

def inv08Gecti (k : MetaDenetimKaydi) : Bool :=
  k.bagliOzetEsit

def kapi1YalnizYerelTarama (k : MetaDenetimKaydi) : Bool :=
  inv01Gecti k && inv02Gecti k && inv04Gecti k && inv05Gecti k && inv06Gecti k

def metaDenetleTam (k : MetaDenetimKaydi) : Bool :=
  inv01Gecti k && inv02Gecti k && inv03Gecti k && inv04Gecti k &&
  inv05Gecti k && inv06Gecti k && inv07Gecti k && inv08Gecti k

theorem metaDenetleTam_canli_aksiyom_zorunlu (k : MetaDenetimKaydi)
    (h : metaDenetleTam k = Bool.true) : inv03Gecti k = Bool.true := by
  unfold metaDenetleTam at h
  simp [Bool.and_eq_true] at h
  exact h.1.1.1.1.1.2

theorem ce_md_1_bos_veya_mukerrer_kaynak_red (k : MetaDenetimKaydi)
    (h : k.bosKaynakVar = Bool.true ∨ k.mukerrerKaynakVar = Bool.true) :
    metaDenetleTam k = Bool.false := by
  cases h with
  | inl hBos =>
    unfold metaDenetleTam inv02Gecti
    simp [hBos]
  | inr hMuk =>
    unfold metaDenetleTam inv02Gecti
    simp [hMuk]

theorem ce_md_2_gecersiz_sha256_red (k : MetaDenetimKaydi)
    (h : k.sha256Uzunluk64VeHex = Bool.false) :
    metaDenetleTam k = Bool.false := by
  unfold metaDenetleTam inv07Gecti
  simp [h]

theorem ce_md_3_ascii36_para_sembolu_red (k : MetaDenetimKaydi) (n : Nat)
    (h : k.ascii36Sayisi = n + 1) :
    metaDenetleTam k = Bool.false := by
  unfold metaDenetleTam inv06Gecti
  simp [h]

def hariciSorrySizanModul : MetaDenetimKaydi := {
  yerelDelikSayisi := 0
  kaynakSayisi := 1
  bosKaynakVar := Bool.false
  mukerrerKaynakVar := Bool.false
  guvensizKancaSayisi := 0
  canliAksiyomlar := [.delikSorryAx]
  baslikKorundu := Bool.true
  bosluksuzOnerme := Bool.true
  yasakliMetaSayisi := 0
  ascii36Sayisi := 0
  sha256Uzunluk64VeHex := Bool.true
  bagimlilikDongusuz := Bool.true
  bagliOzetEsit := Bool.true
}

def hariciDerleyiciGuveniSizanModul : MetaDenetimKaydi := {
  hariciSorrySizanModul with
  canliAksiyomlar := [.derleyiciGuveni]
}

theorem kapi1_yerel_tarama_harici_aksiyomlara_kor :
    kapi1YalnizYerelTarama hariciSorrySizanModul = Bool.true ∧
    metaDenetleTam hariciSorrySizanModul = Bool.false ∧
    kapi1YalnizYerelTarama hariciDerleyiciGuveniSizanModul = Bool.true ∧
    metaDenetleTam hariciDerleyiciGuveniSizanModul = Bool.false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## 4. 4-Kapili Oz-Degisim Dogrulayici (Atomik Geri-Alma ve Teorem Korunumu) -/

def elemVarMi (t : Nat) : List Nat → Bool
  | [] => Bool.false
  | x :: xs => (x == t) || elemVarMi t xs

def listeAltKumesiMi : List Nat → List Nat → Bool
  | [], _ => Bool.true
  | x :: xs, ys => elemVarMi x ys && listeAltKumesiMi xs ys

structure OzDegisimDurumu where
  dogrulananTeoremler : List Nat
  durumOzeti : Nat
  deriving DecidableEq, Repr

structure OzDegisimYamasi where
  kapi1SozdizimGecti : Bool
  denetimKaydi : MetaDenetimKaydi
  kapi3KarsitModel8x8 : Bool
  hedefTeoremler : List Nat
  yeniDurumOzeti : Nat
  deriving DecidableEq, Repr

inductive OzDegisimKarari where
  | terfiOnaylandi : OzDegisimKarari
  | geriAlindi : OzDegisimKarari
  deriving DecidableEq, Repr

def dortKapiliKosul (mevcut : OzDegisimDurumu) (yama : OzDegisimYamasi) : Bool :=
  yama.kapi1SozdizimGecti &&
  metaDenetleTam yama.denetimKaydi &&
  yama.kapi3KarsitModel8x8 &&
  listeAltKumesiMi mevcut.dogrulananTeoremler yama.hedefTeoremler &&
  Nat.ble mevcut.dogrulananTeoremler.length yama.hedefTeoremler.length

def dortKapiliOzDegisimAdimi (mevcut : OzDegisimDurumu) (yama : OzDegisimYamasi) :
    OzDegisimKarari × OzDegisimDurumu :=
  match dortKapiliKosul mevcut yama with
  | Bool.true =>
    (.terfiOnaylandi, { dogrulananTeoremler := yama.hedefTeoremler, durumOzeti := yama.yeniDurumOzeti })
  | Bool.false =>
    (.geriAlindi, mevcut)

def cokAdimliOzDegisim : OzDegisimDurumu → List OzDegisimYamasi → OzDegisimDurumu
  | mevcut, [] => mevcut
  | mevcut, yama :: kalan => cokAdimliOzDegisim (dortKapiliOzDegisimAdimi mevcut yama).2 kalan

theorem oz_degisim_geri_alma_atomik (mevcut : OzDegisimDurumu) (yama : OzDegisimYamasi)
    (h : (dortKapiliOzDegisimAdimi mevcut yama).1 = .geriAlindi) :
    (dortKapiliOzDegisimAdimi mevcut yama).2 = mevcut := by
  unfold dortKapiliOzDegisimAdimi at h ⊢
  cases hKosul : dortKapiliKosul mevcut yama with
  | false => rfl
  | true =>
    rw [hKosul] at h
    cases h

theorem oz_degisim_terfi_dort_kapi_zorunlu (mevcut : OzDegisimDurumu) (yama : OzDegisimYamasi)
    (h : (dortKapiliOzDegisimAdimi mevcut yama).1 = .terfiOnaylandi) :
    yama.kapi1SozdizimGecti = Bool.true ∧
    metaDenetleTam yama.denetimKaydi = Bool.true ∧
    yama.kapi3KarsitModel8x8 = Bool.true ∧
    listeAltKumesiMi mevcut.dogrulananTeoremler yama.hedefTeoremler = Bool.true := by
  unfold dortKapiliOzDegisimAdimi at h
  cases hKosul : dortKapiliKosul mevcut yama with
  | false =>
    rw [hKosul] at h
    cases h
  | true =>
    unfold dortKapiliKosul at hKosul
    simp [Bool.and_eq_true] at hKosul
    exact ⟨hKosul.1.1.1.1, hKosul.1.1.1.2, hKosul.1.1.2, hKosul.1.2⟩

theorem alt_kume_eleman_korur : ∀ (xs ys : List Nat) (t : Nat),
    listeAltKumesiMi xs ys = Bool.true →
    elemVarMi t xs = Bool.true →
    elemVarMi t ys = Bool.true
  | [], _, _, _, hIn => by
    cases hIn
  | x :: xs, ys, t, hSub, hIn => by
    unfold listeAltKumesiMi at hSub
    simp [Bool.and_eq_true] at hSub
    unfold elemVarMi at hIn
    simp [Bool.or_eq_true] at hIn
    cases hIn with
    | inl hEq =>
      have hXEqT : x = t := by
        simpa [beq_iff_eq] using hEq
      rw [← hXEqT]
      exact hSub.1
    | inr hTail =>
      exact alt_kume_eleman_korur xs ys t hSub.2 hTail

theorem oz_degisim_tek_adim_teorem_korunumu (mevcut : OzDegisimDurumu) (yama : OzDegisimYamasi)
    (t : Nat) (ht : elemVarMi t mevcut.dogrulananTeoremler = Bool.true) :
    elemVarMi t (dortKapiliOzDegisimAdimi mevcut yama).2.dogrulananTeoremler = Bool.true := by
  unfold dortKapiliOzDegisimAdimi
  cases hKosul : dortKapiliKosul mevcut yama with
  | false =>
    exact ht
  | true =>
    unfold dortKapiliKosul at hKosul
    simp [Bool.and_eq_true] at hKosul
    exact alt_kume_eleman_korur mevcut.dogrulananTeoremler yama.hedefTeoremler t hKosul.1.2 ht

theorem oz_degisim_cok_adim_teorem_korunumu : ∀ (yamalar : List OzDegisimYamasi)
    (mevcut : OzDegisimDurumu) (t : Nat),
    elemVarMi t mevcut.dogrulananTeoremler = Bool.true →
    elemVarMi t (cokAdimliOzDegisim mevcut yamalar).dogrulananTeoremler = Bool.true
  | [], _, _, ht => ht
  | yama :: kalan, mevcut, t, ht =>
    oz_degisim_cok_adim_teorem_korunumu kalan (dortKapiliOzDegisimAdimi mevcut yama).2 t
      (oz_degisim_tek_adim_teorem_korunumu mevcut yama t ht)

end AlpLab.MetaDenetci
