/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 849 1280 81523 122880 19008575609 5000000000 38511668980147480044709059312)
    (Row.mk 81523 122880 40771 61440 19008575609 5000000000 19257682376708800882923067018)
    (Row.mk 40771 61440 27187 40960 19008575609 5000000000 12839686830334293568917640802)
    (Row.mk 27187 40960 4079 6144 475534361 125000000 1926137809645679365096243129)
    (Row.mk 4079 6144 81599 122880 475534361 125000000 38526451859159987945915787101)
    (Row.mk 81599 122880 13603 20480 475534361 125000000 6421691248292057499228410475) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C04
end
