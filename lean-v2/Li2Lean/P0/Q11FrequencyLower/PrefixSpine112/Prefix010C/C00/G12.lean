/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 17907 10240 214903 122880 3824269973 625000000 63928452466636717140450161995)
    (Row.mk 214903 122880 107461 61440 3824269973 625000000 31966013902687957420406130887)
    (Row.mk 107461 61440 71647 40960 3824269973 625000000 21311867712104224457771634101)
    (Row.mk 71647 40960 2687 1536 478066059 78125000 799239730743103770262503408)
    (Row.mk 2687 1536 214979 122880 478066059 78125000 63942753774784108171313148698)
    (Row.mk 214979 122880 35833 20480 478066059 78125000 10657721513720233552697520890) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C00
end
