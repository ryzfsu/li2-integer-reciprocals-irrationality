/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 17299 10240 207607 122880 30355592583 5000000000 62554932907483380870769314272)
    (Row.mk 207607 122880 103813 61440 30355592583 5000000000 31279255671001466970702780846)
    (Row.mk 103813 61440 13843 8192 30355592583 5000000000 4170805984546317162882844834)
    (Row.mk 13843 8192 12979 7680 30357224077 5000000000 3910354261628767517680657544)
    (Row.mk 12979 7680 207683 122880 30357224077 5000000000 62569246595600931036750346882)
    (Row.mk 207683 122880 34617 20480 30357224077 5000000000 10428804166136356325185179828) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C00
end
