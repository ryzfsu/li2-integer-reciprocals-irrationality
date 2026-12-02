/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 887 1280 85171 122880 19810964917 5000000000 39220614840024630904634042271)
    (Row.mk 85171 122880 8519 12288 19810964917 5000000000 3922430394554112139056061394)
    (Row.mk 8519 12288 28403 40960 19810964917 5000000000 13075997672424303196675249611)
    (Row.mk 28403 40960 21307 30720 7929295849 2000000000 9807920513807381532776689047)
    (Row.mk 21307 30720 85247 122880 7929295849 2000000000 39235371059420497970236672006)
    (Row.mk 85247 122880 14211 20480 7929295849 2000000000 6539843338309224732335364808) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C04
end
