/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 26751 20480 32105 24576 60753211399 10000000000 10731551464877112060360644478)
    (Row.mk 32105 24576 5017 3840 60753211399 10000000000 1676917556441361481224809428)
    (Row.mk 5017 3840 53521 40960 60753211399 10000000000 17888322091555612265402964083)
    (Row.mk 53521 40960 80291 61440 60760367287 10000000000 26834285365009013516507055305)
    (Row.mk 80291 61440 160601 122880 60760367287 10000000000 53672175172179795925889769233)
    (Row.mk 160601 122880 2677 2048 60760367287 10000000000 894596326685913342791332685) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C01
end
