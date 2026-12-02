/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 3123 2560 149923 122880 29570119361 5000000000 51644318177855706915766035094)
    (Row.mk 149923 122880 74971 61440 29570119361 5000000000 25823965229514796417515870434)
    (Row.mk 74971 61440 49987 40960 29570119361 5000000000 17217180908468219909120884724)
    (Row.mk 49987 40960 7499 6144 59150304411 10000000000 2582757748849200612769226955)
    (Row.mk 7499 6144 149999 122880 59150304411 10000000000 51658767213770754200631261560)
    (Row.mk 149999 122880 25003 20480 59150304411 10000000000 8610396572627998077310284745) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C02
end
