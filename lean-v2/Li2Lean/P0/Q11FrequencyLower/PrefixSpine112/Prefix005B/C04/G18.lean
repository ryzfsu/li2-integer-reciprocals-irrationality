/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 23369 20480 140233 122880 28615992163 5000000000 49800054765815705055291050408)
    (Row.mk 140233 122880 35063 30720 28615992163 5000000000 12450918754870280956114003192)
    (Row.mk 35063 30720 46757 40960 28615992163 5000000000 16602431752214023223106381152)
    (Row.mk 46757 40960 14029 12288 14311078431 2500000000 4981091547730214120510141413)
    (Row.mk 14029 12288 140309 122880 14311078431 2500000000 49814535681464935984521069284)
    (Row.mk 140309 122880 5847 5120 14311078431 2500000000 2075756494547252104091316427) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C04
end
