/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 25269 20480 151633 122880 59436003947 10000000000 51969364576733487457801380517)
    (Row.mk 151633 122880 37913 30720 59436003947 10000000000 12993243884586281958813016283)
    (Row.mk 37913 30720 50557 40960 59436003947 10000000000 17325528828477958976569294733)
    (Row.mk 50557 40960 15169 12288 59445639667 10000000000 5198019741800276135868493754)
    (Row.mk 15169 12288 151709 122880 59445639667 10000000000 51983808336054806886583407163)
    (Row.mk 151709 122880 3161 2560 59445639667 10000000000 1083071234158188300520672604) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C05
end
