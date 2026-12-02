/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 17023 20480 102157 122880 11574707633 2500000000 42506231200459772257922338327)
    (Row.mk 102157 122880 3193 3840 11574707633 2500000000 1328434172318320040304856321)
    (Row.mk 3193 3840 6813 8192 11574707633 2500000000 2834237053424786803235903403)
    (Row.mk 6813 8192 51107 61440 11579806951 2500000000 21258609031011656481205816191)
    (Row.mk 51107 61440 102233 122880 11579806951 2500000000 42520880296147630047007115825)
    (Row.mk 102233 122880 8521 10240 11579806951 2500000000 3543711875312633908877642135) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C01
end
