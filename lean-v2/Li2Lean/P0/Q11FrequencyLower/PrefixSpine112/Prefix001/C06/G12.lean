/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 6583 10240 15803 24576 18436784683 5000000000 7604701917173308258907138455)
    (Row.mk 15803 24576 39517 61440 18436784683 5000000000 19013605080650567707190503713)
    (Row.mk 39517 61440 26351 40960 18436784683 5000000000 12676970233219637649597771140)
    (Row.mk 26351 40960 2471 3840 18449971943 5000000000 1188581600029709248435044127)
    (Row.mk 2471 3840 79091 122880 18449971943 5000000000 38038311665187302150307612087)
    (Row.mk 79091 122880 2637 4096 18449971943 5000000000 1268067069745984832169801470) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C06
end
