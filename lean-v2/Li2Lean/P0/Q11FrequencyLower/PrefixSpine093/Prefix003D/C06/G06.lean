/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 3967 4096 119029 122880 51800872039 10000000000 45748653415765619192925907763)
    (Row.mk 119029 122880 14881 15360 51800872039 10000000000 5719036825872534885202065742)
    (Row.mk 14881 15360 39689 40960 51800872039 10000000000 15251978592302111523890962606)
    (Row.mk 39689 40960 59543 61440 51817681243 10000000000 22879788462774433789024992237)
    (Row.mk 59543 61440 23821 24576 51817681243 10000000000 9152643610582591673726610624)
    (Row.mk 23821 24576 9927 10240 51817681243 10000000000 3813904929916973797076366061) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C06
end
