/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 29221 20480 35069 24576 15473017657 2500000000 11293088666329085668447357262)
    (Row.mk 35069 24576 43841 30720 15473017657 2500000000 14117259568932991080759491328)
    (Row.mk 43841 30720 58461 40960 15473017657 2500000000 18824211069498559636959138983)
    (Row.mk 58461 40960 87701 61440 61892848537 10000000000 28238114064969367165664784245)
    (Row.mk 87701 61440 175421 122880 61892848537 10000000000 56479823040063292252661058912)
    (Row.mk 175421 122880 731 512 61892848537 10000000000 235347574745297974108385091) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C01
end
