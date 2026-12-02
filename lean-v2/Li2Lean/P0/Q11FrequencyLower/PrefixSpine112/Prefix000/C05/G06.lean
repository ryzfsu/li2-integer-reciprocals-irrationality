/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 10639 20480 63853 122880 29016811731 10000000000 35057630127589138136457660339)
    (Row.mk 63853 122880 499 960 29016811731 10000000000 273916907417026401308331222)
    (Row.mk 499 960 21297 40960 29016811731 10000000000 11688366041288484290334263618)
    (Row.mk 21297 40960 6391 12288 14525591933 5000000000 3506883205106246886417833784)
    (Row.mk 6391 12288 63929 122880 14525591933 5000000000 35072565930985530938071034103)
    (Row.mk 63929 122880 5329 10240 14525591933 5000000000 2923024980304144671787977305) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C05
end
