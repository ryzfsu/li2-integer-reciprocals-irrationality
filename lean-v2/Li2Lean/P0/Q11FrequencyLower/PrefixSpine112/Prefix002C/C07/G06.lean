/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 16871 20480 20249 24576 9194149151 2000000000 8466081758890045549918569111)
    (Row.mk 20249 24576 6329 7680 9194149151 2000000000 2645879524390835148040577009)
    (Row.mk 6329 7680 33761 40960 9194149151 2000000000 14112578653061175235529663857)
    (Row.mk 33761 40960 50651 61440 22995673303 5000000000 21170699750623846637796071787)
    (Row.mk 50651 61440 101321 122880 22995673303 5000000000 42345063016452838122709557809)
    (Row.mk 101321 122880 1689 2048 22995673303 5000000000 705812108413432180516224386) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C07
end
