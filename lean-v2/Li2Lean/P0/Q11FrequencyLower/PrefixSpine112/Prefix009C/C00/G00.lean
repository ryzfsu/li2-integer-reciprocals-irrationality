/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 521 320 200083 122880 30184423667 5000000000 61137202975322558429022690833)
    (Row.mk 200083 122880 100051 61440 30184423667 5000000000 30570392411745154606191707571)
    (Row.mk 100051 61440 66707 40960 30184423667 5000000000 20381455554245828646516998156)
    (Row.mk 66707 40960 10007 6144 1509266327 250000000 3057397424653282811068176562)
    (Row.mk 10007 6144 200159 122880 1509266327 250000000 61151530314476387297477277684)
    (Row.mk 200159 122880 33363 20480 1509266327 250000000 10192518687828541006079603533) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C00
end
