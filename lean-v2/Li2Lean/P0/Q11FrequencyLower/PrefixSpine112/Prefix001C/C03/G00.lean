/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 3529 5120 16943 24576 19712482859 5000000000 7826413229474784948630394635)
    (Row.mk 16943 24576 42367 61440 19712482859 5000000000 19567878033296018319571782747)
    (Row.mk 42367 61440 28251 40960 19712482859 5000000000 13046481983931868320569469916)
    (Row.mk 28251 40960 21193 30720 19724820851 5000000000 9785783950748562250903413253)
    (Row.mk 21193 30720 84791 122880 19724820851 5000000000 39146825620197584342262746618)
    (Row.mk 84791 122880 2827 4096 19724820851 5000000000 1305017180113840761384325904) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C03
end
