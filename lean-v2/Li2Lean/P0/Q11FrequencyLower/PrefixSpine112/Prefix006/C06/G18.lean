/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 5069 4096 152089 122880 59512681921 10000000000 52056023653211683987242186546)
    (Row.mk 152089 122880 38027 30720 59512681921 10000000000 13014908566776889133266140782)
    (Row.mk 38027 30720 50709 40960 59512681921 10000000000 17354414955517647257217023287)
    (Row.mk 50709 40960 76073 61440 59522200953 10000000000 26033427725775422964786778719)
    (Row.mk 76073 61440 30433 24576 59522200953 10000000000 10414093204420854877513008591)
    (Row.mk 30433 24576 6341 5120 59522200953 10000000000 2169753190759009653367553363) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C06
end
