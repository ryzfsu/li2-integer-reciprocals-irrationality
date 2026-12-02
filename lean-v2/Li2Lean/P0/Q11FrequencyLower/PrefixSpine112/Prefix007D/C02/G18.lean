/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 29297 20480 175801 122880 3868575863 625000000 56551718868994017746704907931)
    (Row.mk 175801 122880 8791 6144 3868575863 625000000 2827765677096424424575836615)
    (Row.mk 8791 6144 58613 40960 3868575863 625000000 18852969401197292602389230915)
    (Row.mk 58613 40960 87929 61440 967151257 156250000 28281251426993167296922349657)
    (Row.mk 87929 61440 175877 122880 967151257 156250000 56566097493114007198767496941)
    (Row.mk 175877 122880 7329 5120 967151257 156250000 2357070505040710142348693025) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C02
end
