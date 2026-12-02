/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 5239 5120 25151 24576 5370272901 1000000000 9407268239728752754740732295)
    (Row.mk 25151 24576 62887 61440 5370272901 1000000000 23519987579781296477759613738)
    (Row.mk 62887 61440 41931 40960 5370272901 1000000000 15681203033631223625075828672)
    (Row.mk 41931 40960 31453 30720 3357383869 625000000 11761810755660384105472237430)
    (Row.mk 31453 30720 125831 122880 3357383869 625000000 47050876924810727057883918789)
    (Row.mk 125831 122880 4195 4096 3357383869 625000000 1568483693580192627316075352) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C05
end
