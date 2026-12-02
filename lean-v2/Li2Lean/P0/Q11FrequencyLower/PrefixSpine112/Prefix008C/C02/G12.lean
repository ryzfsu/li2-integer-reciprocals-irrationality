/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 15551 10240 186631 122880 15160388843 2500000000 58598918323791257800669907576)
    (Row.mk 186631 122880 18665 12288 15160388843 2500000000 5860250690445753403022850191)
    (Row.mk 18665 12288 62223 40960 15160388843 2500000000 19535365158331053924139300338)
    (Row.mk 62223 40960 2917 1920 12126907733 2000000000 915776313053125029281050788)
    (Row.mk 2917 1920 186707 122880 12126907733 2000000000 58613272585679914720717430702)
    (Row.mk 186707 122880 31121 20480 12126907733 2000000000 9769476854305793372927562487) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C02
end
