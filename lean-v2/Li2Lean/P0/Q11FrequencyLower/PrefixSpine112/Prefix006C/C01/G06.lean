/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 26143 20480 156877 122880 60259725831 10000000000 52965449130412887297805204127)
    (Row.mk 156877 122880 4903 3840 60259725831 10000000000 1655283006115003306247541883)
    (Row.mk 4903 3840 10461 8192 60259725831 10000000000 3531510883148561964701353939)
    (Row.mk 10461 8192 78467 61440 60267958089 10000000000 26488135142530330294233211643)
    (Row.mk 78467 61440 156953 122880 60267958089 10000000000 52979877309179600658817485158)
    (Row.mk 156953 122880 13081 10240 60267958089 10000000000 4415290359965670867757953018) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C01
end
