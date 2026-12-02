/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 2667 2560 25607 24576 54310009679 10000000000 9494455583089775500957756256)
    (Row.mk 25607 24576 64027 61440 54310009679 10000000000 23737954778924591242235724740)
    (Row.mk 64027 61440 42691 40960 54310009679 10000000000 15826513727065458053958590348)
    (Row.mk 42691 40960 32023 30720 54324948607 10000000000 11870793196373706054021475618)
    (Row.mk 32023 30720 128111 122880 54324948607 10000000000 47486804370748902965943606371)
    (Row.mk 128111 122880 4271 4096 54324948607 10000000000 1583014531232099312352862310) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C02
end
