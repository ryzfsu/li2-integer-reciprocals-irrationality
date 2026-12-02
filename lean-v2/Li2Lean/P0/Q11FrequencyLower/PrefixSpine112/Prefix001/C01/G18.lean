/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 2561 4096 76849 122880 35857473891 10000000000 37601398172417588193709734064)
    (Row.mk 76849 122880 19217 30720 35857473891 10000000000 9401275761664818658625112372)
    (Row.mk 19217 30720 25629 40960 35857473891 10000000000 12536269294187181962469461366)
    (Row.mk 25629 40960 38453 61440 35884567593 10000000000 18806256340067865630014354348)
    (Row.mk 38453 61440 15385 24576 35884567593 10000000000 7523243487878631095901546885)
    (Row.mk 15385 24576 1603 2560 35884567593 10000000000 783748378340523722810701673) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C01
end
