/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 21659 20480 129973 122880 54811258131 10000000000 47842608042574645311629589536)
    (Row.mk 129973 122880 16249 15360 54811258131 10000000000 5980779720480577760810190409)
    (Row.mk 16249 15360 43337 40960 54811258131 10000000000 15949955822166827146067525765)
    (Row.mk 43337 40960 13003 12288 1370644803 250000000 4785349715054645902659633907)
    (Row.mk 13003 12288 130049 122880 1370644803 250000000 47857126815986789204752596473)
    (Row.mk 130049 122880 10839 10240 1370644803 250000000 3988396371902142084963274671) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C06
end
