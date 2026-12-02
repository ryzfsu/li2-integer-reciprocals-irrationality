/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 16909 20480 101473 122880 46053072561 10000000000 42374370172005131944206040808)
    (Row.mk 101473 122880 25373 30720 46053072561 10000000000 10594508361448113303637387574)
    (Row.mk 25373 30720 33837 40960 46053072561 10000000000 14127232230930115631807518246)
    (Row.mk 33837 40960 10153 12288 4607362237 1000000000 4238535991300575899061460648)
    (Row.mk 10153 12288 101549 122880 4607362237 1000000000 42389023106445633052071963385)
    (Row.mk 101549 122880 529 640 4607362237 1000000000 220795241005817240526045776) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C07
end
