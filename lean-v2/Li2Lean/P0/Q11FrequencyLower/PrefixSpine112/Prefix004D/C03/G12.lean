/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 11029 10240 132367 122880 55411371651 10000000000 48299807702169056216721740674)
    (Row.mk 132367 122880 66193 61440 55411371651 10000000000 24151717555497894275490600944)
    (Row.mk 66193 61440 8827 8192 55411371651 10000000000 3220470833448798030441299120)
    (Row.mk 8827 8192 16553 15360 27712700869 5000000000 6038836234297709612626474778)
    (Row.mk 16553 15360 132443 122880 27712700869 5000000000 48314317228948981607446420723)
    (Row.mk 132443 122880 22077 20480 27712700869 5000000000 8052990760906326175934492417) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C03
end
