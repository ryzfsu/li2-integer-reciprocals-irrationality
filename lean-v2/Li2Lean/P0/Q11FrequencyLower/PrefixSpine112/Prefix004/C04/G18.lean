/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 20329 20480 121993 122880 52659309891 10000000000 46316424981347876827248310254)
    (Row.mk 121993 122880 30503 30720 52659309891 10000000000 11580015727993567393108294273)
    (Row.mk 30503 30720 40677 40960 52659309891 10000000000 15441233607361778970433404144)
    (Row.mk 40677 40960 12205 12288 6584438233 1250000000 4632733871168591181581389424)
    (Row.mk 12205 12288 122069 122880 6584438233 1250000000 46330976580780825712762702530)
    (Row.mk 122069 122880 5087 5120 6584438233 1250000000 1930608934557287853516128708) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C04
end
