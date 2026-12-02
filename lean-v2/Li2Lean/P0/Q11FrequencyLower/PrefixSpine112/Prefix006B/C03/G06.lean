/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 25687 20480 154141 122880 14961508183 2500000000 52445887068289886665409736126)
    (Row.mk 154141 122880 1927 1536 14961508183 2500000000 655618701734150322418671195)
    (Row.mk 1927 1536 51393 40960 14961508183 2500000000 17484368398347841233919416428)
    (Row.mk 51393 40960 77099 61440 29927507477 5000000000 26228357118613648491164122622)
    (Row.mk 77099 61440 154217 122880 29927507477 5000000000 52460323265286261413317606597)
    (Row.mk 154217 122880 12853 10240 29927507477 5000000000 4371994356601944329926430419) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C03
end
