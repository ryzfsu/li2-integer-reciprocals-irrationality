/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 1955 2048 117319 122880 6411387959 1250000000 45420858386577769752197384162)
    (Row.mk 117319 122880 58669 61440 6411387959 1250000000 22712250757393053571462118955)
    (Row.mk 58669 61440 39119 40960 6411387959 1250000000 15142714873747212261832875885)
    (Row.mk 39119 40960 917 960 51308267339 10000000000 354935841452731184799549240)
    (Row.mk 917 960 23479 24576 51308267339 10000000000 9087086153783040602858208307)
    (Row.mk 23479 24576 19569 20480 51308267339 10000000000 7573178968357283403550836167) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C02
end
