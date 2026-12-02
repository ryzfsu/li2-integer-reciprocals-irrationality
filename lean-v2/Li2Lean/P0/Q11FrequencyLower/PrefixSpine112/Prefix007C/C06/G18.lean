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

theorem g18 : chainSix packedCoefficients
    (Row.mk 28993 20480 173977 122880 30931236689 5000000000 56206577460195352937049815602)
    (Row.mk 173977 122880 43499 30720 30931236689 5000000000 14052543306310926775837188805)
    (Row.mk 43499 30720 11601 8192 30931236689 5000000000 3747584598587472211003344495)
    (Row.mk 11601 8192 87017 61440 61864108651 10000000000 28108682360451341978026382109)
    (Row.mk 87017 61440 174053 122880 61864108651 10000000000 56220960451517711739675200527)
    (Row.mk 174053 122880 7253 5120 61864108651 10000000000 2342689840444140342035125907) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C06
end
