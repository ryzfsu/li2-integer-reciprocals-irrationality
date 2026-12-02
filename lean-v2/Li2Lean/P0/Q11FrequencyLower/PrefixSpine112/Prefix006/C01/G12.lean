/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 12473 10240 29939 24576 59099834707 10000000000 10320193929665978102284683799)
    (Row.mk 29939 24576 74857 61440 59099834707 10000000000 25802291053666044794684164216)
    (Row.mk 74857 61440 49911 40960 59099834707 10000000000 17202731517166048282717696030)
    (Row.mk 49911 40960 18719 15360 738874461 125000000 6451475872603896443534561706)
    (Row.mk 18719 15360 149771 122880 738874461 125000000 51615419395334284065331574373)
    (Row.mk 149771 122880 4993 4096 738874461 125000000 1720634393167019863010806037) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C01
end
