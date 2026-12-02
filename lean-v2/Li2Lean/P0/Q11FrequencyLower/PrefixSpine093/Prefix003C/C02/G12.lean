/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 9471 10240 113671 122880 12541990407 2500000000 44720968363188010375709181106)
    (Row.mk 113671 122880 11369 12288 12541990407 2500000000 4472461576698264859336302305)
    (Row.mk 11369 12288 37903 40960 12541990407 2500000000 14909421049329066704025132776)
    (Row.mk 37903 40960 1777 1920 25092942671 5000000000 698936101659488121136090454)
    (Row.mk 1777 1920 113747 122880 25092942671 5000000000 44735557841648340483215914374)
    (Row.mk 113747 122880 18961 20480 25092942671 5000000000 7456534192386012236568900226) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C02
end
