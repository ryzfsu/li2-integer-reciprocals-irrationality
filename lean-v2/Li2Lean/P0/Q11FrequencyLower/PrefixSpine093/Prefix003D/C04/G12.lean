/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 9851 10240 118231 122880 6445537937 1250000000 45595704093588910912184049841)
    (Row.mk 118231 122880 11825 12288 6445537937 1250000000 4559934618353584014961578323)
    (Row.mk 11825 12288 39423 40960 6445537937 1250000000 15200996083993076071658616648)
    (Row.mk 39423 40960 7393 7680 51581278027 10000000000 2850414393682764176104232717)
    (Row.mk 7393 7680 118307 122880 51581278027 10000000000 45610272324375985991204121513)
    (Row.mk 118307 122880 19721 20480 51581278027 10000000000 7602319054723275682316722320) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C04
end
