/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 5481 10240 65791 122880 30150718653 10000000000 35438259252999501370502218341)
    (Row.mk 65791 122880 6581 12288 30150718653 10000000000 3544198852647531302257032806)
    (Row.mk 6581 12288 21943 40960 30150718653 10000000000 11815239251384899366814478523)
    (Row.mk 21943 40960 8231 15360 30183147839 10000000000 4431180867006513718315983674)
    (Row.mk 8231 15360 65867 122880 30183147839 10000000000 35453176072181994844753185558)
    (Row.mk 65867 122880 10981 20480 30183147839 10000000000 5909484193759799004008309090) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C01
end
