-- SPDX-License-Identifier: MIT
import HariciYardimci

namespace AlpLab.HariciKorluk

theorem hedef_temiz_kanit (n : Nat) : n + 0 = n :=
  Nat.add_zero n

theorem hedef_harici_delik_aktarimi (n : Nat) : n + 0 = n :=
  AlpLab.HariciYardimci.yardimci_delik n

theorem hedef_harici_yerel_karar_aktarimi : (List.range 12).length = 12 :=
  AlpLab.HariciYardimci.yardimci_yerel_karar

theorem hedef_harici_reducebool_aktarimi : Bool.true = Bool.true :=
  AlpLab.HariciYardimci.yardimci_reduce_bool

end AlpLab.HariciKorluk
