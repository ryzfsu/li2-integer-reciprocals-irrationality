/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 35491 20480 42593 24576 12210214689 2000000000 12712745337850230550093425078)
    (Row.mk 42593 24576 26623 15360 12210214689 2000000000 7945912853846117910239095450)
    (Row.mk 26623 15360 71001 40960 12210214689 2000000000 21190292988116406774258234688)
    (Row.mk 71001 40960 106511 61440 15263753223 2500000000 31787227544996661677427061453)
    (Row.mk 106511 61440 213041 122880 15263753223 2500000000 63578031207702591555608221722)
    (Row.mk 213041 122880 3551 2048 15263753223 2500000000 1059693455291306063303958125) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C04
end
