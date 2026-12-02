/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 21583 20480 129517 122880 54694556461 10000000000 47755489136824277027822775503)
    (Row.mk 129517 122880 253 240 54694556461 10000000000 93279529894740578835378672)
    (Row.mk 253 240 8637 8192 54694556461 10000000000 3184183297111593939443707003)
    (Row.mk 8637 8192 64787 61440 27354592971 5000000000 23883189794264371193403906432)
    (Row.mk 64787 61440 129593 122880 27354592971 5000000000 47770009701675942105255918619)
    (Row.mk 129593 122880 10801 10240 27354592971 5000000000 3981136649676647732044062719) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C05
end
