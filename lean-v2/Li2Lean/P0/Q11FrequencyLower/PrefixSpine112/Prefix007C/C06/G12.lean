/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 14487 10240 173863 122880 61859102323 10000000000 56185002628702257104147904061)
    (Row.mk 173863 122880 86941 61440 61859102323 10000000000 28094299231338385692981143834)
    (Row.mk 86941 61440 57967 40960 61859102323 10000000000 18730731428386026189042412979)
    (Row.mk 57967 40960 1087 768 7732600569 1250000000 351223688100927405680949230)
    (Row.mk 1087 768 173939 122880 7732600569 1250000000 56199385895649896101042015452)
    (Row.mk 173939 122880 28993 20480 7732600569 1250000000 9367163613944136210247926283) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C06
end
