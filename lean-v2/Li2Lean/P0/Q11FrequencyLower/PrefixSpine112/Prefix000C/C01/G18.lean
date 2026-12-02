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

theorem g18 : chainSix packedCoefficients
    (Row.mk 11589 20480 69553 122880 16104492023 5000000000 36175780269082492448799599599)
    (Row.mk 69553 122880 17393 30720 16104492023 5000000000 9044875187245349980422147669)
    (Row.mk 17393 30720 23197 40960 16104492023 5000000000 12061073728609277410694122800)
    (Row.mk 23197 40960 6961 12288 32239066271 10000000000 3618694157963506825970379083)
    (Row.mk 6961 12288 69629 122880 32239066271 10000000000 36190661930416381270426806788)
    (Row.mk 69629 122880 1451 2560 32239066271 10000000000 754049629962188310819155885) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C01
end
