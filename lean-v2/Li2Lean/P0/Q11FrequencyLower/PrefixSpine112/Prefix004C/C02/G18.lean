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

theorem g18 : chainSix packedCoefficients
    (Row.mk 21393 20480 128377 122880 54399465047 10000000000 47537644567091164282945298448)
    (Row.mk 128377 122880 32099 30720 54399465047 10000000000 11885318966800797101648945438)
    (Row.mk 32099 30720 8561 8192 54399465047 10000000000 3169660476556038784820121026)
    (Row.mk 8561 8192 64217 61440 13603583171 2500000000 23774269205253845828414612756)
    (Row.mk 64217 61440 128453 122880 13603583171 2500000000 47552169653708863986339081650)
    (Row.mk 128453 122880 5353 5120 13603583171 2500000000 1981491703247851805705028239) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C02
end
