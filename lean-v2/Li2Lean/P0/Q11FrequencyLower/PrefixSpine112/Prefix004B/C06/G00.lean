/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 2629 2560 126211 122880 10765140197 2000000000 47123550863647891530847587749)
    (Row.mk 126211 122880 12623 12288 10765140197 2000000000 4712718435571054224475345991)
    (Row.mk 12623 12288 42083 40960 10765140197 2000000000 15710272609431327473520020536)
    (Row.mk 42083 40960 31567 30720 53841019241 10000000000 11783612820350679215925616946)
    (Row.mk 31567 30720 126287 122880 53841019241 10000000000 47138084715041248966534046275)
    (Row.mk 126287 122880 21051 20480 53841019241 10000000000 7856953021535680118148271122) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C06
end
