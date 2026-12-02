/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 14791 10240 177511 122880 12378554423 2000000000 56875194543462984198242988080)
    (Row.mk 177511 122880 17753 12288 12378554423 2000000000 5687878821054196573174233716)
    (Row.mk 17753 12288 59183 40960 12378554423 2000000000 18960793955513691060594812533)
    (Row.mk 59183 40960 5549 3840 30945960709 5000000000 1777686734733200199812929400)
    (Row.mk 5549 3840 177587 122880 30945960709 5000000000 56889569145308064677023763018)
    (Row.mk 177587 122880 29601 20480 30945960709 5000000000 9482193794680024467088464308) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C06
end
