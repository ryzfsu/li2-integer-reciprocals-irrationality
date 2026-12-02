/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 147 256 70579 122880 6549229481 2000000000 36376624903135057347573251573)
    (Row.mk 70579 122880 35299 61440 6549229481 2000000000 18190171538532046508697711833)
    (Row.mk 35299 61440 23539 40960 6549229481 2000000000 12128020402883251485252645066)
    (Row.mk 23539 40960 17659 30720 6555145731 2000000000 9096944824476255424845707976)
    (Row.mk 17659 30720 14131 24576 6555145731 2000000000 7278299468968573866521586264)
    (Row.mk 14131 24576 11779 20480 6555145731 2000000000 6065869224912711081720457893) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C04
end
