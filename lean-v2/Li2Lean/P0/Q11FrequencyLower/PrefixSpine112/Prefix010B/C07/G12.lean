/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 17869 10240 214447 122880 61155430261 10000000000 63842641992755930037429583947)
    (Row.mk 214447 122880 107233 61440 61155430261 10000000000 31923108759573551356745959776)
    (Row.mk 107233 61440 14299 8192 61155430261 10000000000 4256652869180288941996173660)
    (Row.mk 14299 8192 26813 15360 30579760971 5000000000 7981671068553617536188408002)
    (Row.mk 26813 15360 214523 122880 30579760971 5000000000 63856944051322236897283778302)
    (Row.mk 214523 122880 35757 20480 30579760971 5000000000 10643419924397589893471203349) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C07
end
