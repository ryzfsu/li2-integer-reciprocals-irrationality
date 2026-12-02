/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 4917 4096 147529 122880 58704857351 10000000000 51189051274945875196208727291)
    (Row.mk 147529 122880 36887 30720 58704857351 10000000000 12798166361478919253335649536)
    (Row.mk 36887 30720 49189 40960 58704857351 10000000000 17065426533896104320399093735)
    (Row.mk 49189 40960 73793 61440 29357753473 5000000000 25599946871133500651880801568)
    (Row.mk 73793 61440 29521 24576 29357753473 5000000000 10240701573530991876573374089)
    (Row.mk 29521 24576 6151 5120 29357753473 5000000000 2133630082410641817438409959) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C04
end
