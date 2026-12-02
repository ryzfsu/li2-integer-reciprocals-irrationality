/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 159 128 152659 122880 7450901421 1250000000 52164335796308024280969012727)
    (Row.mk 152659 122880 76339 61440 7450901421 1250000000 26083972988996780154384084086)
    (Row.mk 76339 61440 50899 40960 7450901421 1250000000 17390518715106143035799844495)
    (Row.mk 50899 40960 38179 30720 1863018227 312500000 13043791574571402914731110014)
    (Row.mk 38179 30720 30547 24576 1863018227 312500000 10435755287379617621711185197)
    (Row.mk 30547 24576 25459 20480 1863018227 312500000 8697064426859806294159402470) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C00
end
