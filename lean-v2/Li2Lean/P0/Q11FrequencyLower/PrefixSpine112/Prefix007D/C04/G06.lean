/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 29411 20480 35297 24576 2476004949 400000000 11336224001832861340059801489)
    (Row.mk 35297 24576 22063 15360 2476004949 400000000 7085589284711214437719046140)
    (Row.mk 22063 15360 58841 40960 2476004949 400000000 18896102845007018730750416775)
    (Row.mk 58841 40960 88271 61440 15475023667 2500000000 28345951390580228939019211397)
    (Row.mk 88271 61440 176561 122880 15475023667 2500000000 56695497016110049118823770081)
    (Row.mk 176561 122880 2943 2048 15475023667 2500000000 944984853997865965466028611) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C04
end
