/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 25991 20480 31193 24576 60125837257 10000000000 10558458761809466257150675586)
    (Row.mk 31193 24576 9749 7680 60125837257 10000000000 3299743846008263511773628637)
    (Row.mk 9749 7680 52001 40960 60125837257 10000000000 17599836416454260514637189744)
    (Row.mk 52001 40960 78011 61440 60134324297 10000000000 26401558474370933547241926239)
    (Row.mk 78011 61440 156041 122880 60134324297 10000000000 52806724634272311795290739763)
    (Row.mk 156041 122880 2601 2048 60134324297 10000000000 880172205099282563581169881) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C07
end
