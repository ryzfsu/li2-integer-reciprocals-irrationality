/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 4073 2560 195523 122880 30138958141 5000000000 60277297721628778183084918641)
    (Row.mk 195523 122880 97771 61440 30138958141 5000000000 30140440878475771384470891051)
    (Row.mk 97771 61440 65187 40960 30138958141 5000000000 20094821927655502460886864453)
    (Row.mk 65187 40960 9779 6144 60278302381 10000000000 3014402489983766601236167943)
    (Row.mk 9779 6144 195599 122880 60278302381 10000000000 60291633807079676296589534871)
    (Row.mk 195599 122880 32603 20480 60278302381 10000000000 10049202967530199900136196729) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C06
end
