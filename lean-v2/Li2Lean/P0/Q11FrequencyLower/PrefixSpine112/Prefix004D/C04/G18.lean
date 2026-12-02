/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 22153 20480 132937 122880 27775564801 5000000000 48408622114091931721936534497)
    (Row.mk 132937 122880 33239 30720 27775564801 5000000000 12103062245492431049035363781)
    (Row.mk 33239 30720 8865 8192 27775564801 5000000000 3227725055458578402454751649)
    (Row.mk 8865 8192 66497 61440 55565038993 10000000000 24209751331911412548797349245)
    (Row.mk 66497 61440 133013 122880 55565038993 10000000000 48423129477806208002362028040)
    (Row.mk 133013 122880 5543 5120 55565038993 10000000000 2017781511409702506074192579) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C04
end
