/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 11513 20480 69097 122880 31967269339 10000000000 36086475801142253989150064310)
    (Row.mk 69097 122880 17279 30720 31967269339 10000000000 9022549329574719722717005150)
    (Row.mk 17279 30720 4609 8192 31967269339 10000000000 2406261252805509560966596336)
    (Row.mk 4609 8192 34577 61440 15998793883 5000000000 18048820111253481045170706328)
    (Row.mk 34577 61440 69173 122880 15998793883 5000000000 36101361609585243761200683087)
    (Row.mk 69173 122880 2883 5120 15998793883 5000000000 1504378456388787149395034083) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C00
end
