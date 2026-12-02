/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 2715 2048 162919 122880 30519110537 5000000000 54111818972984869328812900820)
    (Row.mk 162919 122880 81469 61440 30519110537 5000000000 27057710906444389017582198889)
    (Row.mk 81469 61440 54319 40960 30519110537 5000000000 18039674879975768236034897785)
    (Row.mk 54319 40960 5093 3840 7630576189 1250000000 1691332107940719331567624062)
    (Row.mk 5093 3840 32599 24576 7630576189 1250000000 10825246051083697662125536257)
    (Row.mk 32599 24576 27169 20480 7630576189 1250000000 9021638840646046947628893740) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C06
end
