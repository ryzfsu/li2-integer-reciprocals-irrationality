/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 11399 20480 68413 122880 6320209541 2000000000 35952472183543922146030952532)
    (Row.mk 68413 122880 4277 7680 6320209541 2000000000 2247262204444114576672421773)
    (Row.mk 4277 7680 22817 40960 6320209541 2000000000 11986639438269382237377523688)
    (Row.mk 22817 40960 6847 12288 6326347819 2000000000 3596364131466448395910996822)
    (Row.mk 6847 12288 68489 122880 6326347819 2000000000 35967364270688460524450230513)
    (Row.mk 68489 122880 5709 10240 6326347819 2000000000 2997590598574473847323493782) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C07
end
