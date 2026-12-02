/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 1157 2048 69439 122880 16074366177 5000000000 36153456484842743821843911729)
    (Row.mk 69439 122880 34729 61440 16074366177 5000000000 18078588611667836751677789094)
    (Row.mk 34729 61440 23159 40960 16074366177 5000000000 12053632639565445560847570810)
    (Row.mk 23159 40960 8687 15360 32178872791 10000000000 4520577321367255748279850378)
    (Row.mk 8687 15360 13903 24576 32178872791 10000000000 7233667836014821681825529909)
    (Row.mk 13903 24576 11589 20480 32178872791 10000000000 6028676624352970886133095728) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C01
end
