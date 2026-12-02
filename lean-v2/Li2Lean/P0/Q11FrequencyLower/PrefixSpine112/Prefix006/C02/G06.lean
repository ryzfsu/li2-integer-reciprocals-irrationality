/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 25003 20480 150037 122880 11832071193 2000000000 51665991642978817065376568651)
    (Row.mk 150037 122880 18757 15360 11832071193 2000000000 6458700479425792643166871865)
    (Row.mk 18757 15360 10005 8192 11832071193 2000000000 3444881067536910730938067195)
    (Row.mk 10005 8192 75047 61440 59170393339 10000000000 25838414087961937951205030757)
    (Row.mk 75047 61440 150113 122880 59170393339 10000000000 51680440324020084461985069797)
    (Row.mk 150113 122880 12511 10240 59170393339 10000000000 4307004371445448688796049668) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C02
end
