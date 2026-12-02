/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 3435 4096 103069 122880 46623669009 10000000000 42681992439341546014868906970)
    (Row.mk 103069 122880 6443 7680 46623669009 10000000000 2667853342924950475308017568)
    (Row.mk 6443 7680 34369 40960 46623669009 10000000000 14229771502680820919093639151)
    (Row.mk 34369 40960 51563 61440 46643864133 10000000000 21346487751539027654799594219)
    (Row.mk 51563 61440 20629 24576 46643864133 10000000000 8539327294382545347660763751)
    (Row.mk 20629 24576 8597 10240 46643864133 10000000000 3558358117879434679968124126) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C03
end
