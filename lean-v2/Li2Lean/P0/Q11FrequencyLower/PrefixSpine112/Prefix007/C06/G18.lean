/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 27777 20480 166681 122880 12283470347 2000000000 54824933591657944362317540837)
    (Row.mk 166681 122880 8335 6144 12283470347 2000000000 2741426696672784238221194974)
    (Row.mk 8335 6144 55573 40960 12283470347 2000000000 18277378087627844171982531574)
    (Row.mk 55573 40960 83369 61440 61422400371 10000000000 27417867289971962056605034534)
    (Row.mk 83369 61440 166757 122880 61422400371 10000000000 54839334884639295404319956591)
    (Row.mk 166757 122880 6949 5120 61422400371 10000000000 2285122299040503399557972665) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C06
end
