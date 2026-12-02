/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 32451 20480 38945 24576 60274883797 10000000000 12025351962216925087338224879)
    (Row.mk 38945 24576 24343 15360 60274883797 10000000000 7516293029854909006846790423)
    (Row.mk 24343 15360 64921 40960 60274883797 10000000000 20044642885738678917297286463)
    (Row.mk 64921 40960 97391 61440 941796081 156250000 30068756533108298198733714701)
    (Row.mk 97391 61440 194801 122880 941796081 156250000 60141097465842627456773234097)
    (Row.mk 194801 122880 3247 2048 941796081 156250000 1002411364268263433184217017) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C04
end
