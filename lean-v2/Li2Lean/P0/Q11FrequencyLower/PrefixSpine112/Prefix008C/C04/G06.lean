/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 6247 4096 187429 122880 3027660221 500000000 58749630010597558799613193501)
    (Row.mk 187429 122880 23431 15360 3027660221 500000000 7344152270921688975256013398)
    (Row.mk 23431 15360 62489 40960 3027660221 500000000 19585602104698858879187422388)
    (Row.mk 62489 40960 93743 61440 30273815239 5000000000 29380197225384297457934678589)
    (Row.mk 93743 61440 37501 24576 30273815239 5000000000 11752796515478281558345852688)
    (Row.mk 37501 24576 15627 10240 30273815239 5000000000 4897297557830571330424176043) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C04
end
