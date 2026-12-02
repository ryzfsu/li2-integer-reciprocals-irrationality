/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 13641 20480 16373 24576 19085240841 5000000000 7715637489519411073695537997)
    (Row.mk 16373 24576 20471 30720 19085240841 5000000000 9645470645027023284943746977)
    (Row.mk 20471 30720 27301 40960 19085240841 5000000000 12861859225706179831806825613)
    (Row.mk 27301 40960 40961 61440 38195977299 10000000000 19294636369319296230459826798)
    (Row.mk 40961 61440 81941 122880 38195977299 10000000000 38592967764678446058231164645)
    (Row.mk 81941 122880 683 1024 38195977299 10000000000 321638856293735752564807763) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C04
end
