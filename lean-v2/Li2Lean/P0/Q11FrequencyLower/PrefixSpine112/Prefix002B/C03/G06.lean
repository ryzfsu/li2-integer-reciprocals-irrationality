/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 15959 20480 95773 122880 2745789851 625000000 41274146054965365327472600472)
    (Row.mk 95773 122880 5987 7680 2745789851 625000000 2579863605670616311010511472)
    (Row.mk 5987 7680 31937 40960 2745789851 625000000 13760496432501731864519505272)
    (Row.mk 31937 40960 9583 12288 10988623793 2500000000 4128516087529910344525844901)
    (Row.mk 9583 12288 95849 122880 10988623793 2500000000 41288832424119315984789531007)
    (Row.mk 95849 122880 7989 10240 10988623793 2500000000 3441041995331130154573705605) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C03
end
