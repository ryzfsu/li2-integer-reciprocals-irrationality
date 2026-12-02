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

theorem g18 : chainSix packedCoefficients
    (Row.mk 2637 4096 79129 122880 1846315007 500000000 38045712482538233494227594348)
    (Row.mk 79129 122880 19787 30720 1846315007 500000000 9512353208918543131165864434)
    (Row.mk 19787 30720 26389 40960 1846315007 500000000 12684371050599387510855770656)
    (Row.mk 26389 40960 39593 61440 36952638153 10000000000 19028406715460499842758056515)
    (Row.mk 39593 61440 15841 24576 36952638153 10000000000 7612102734610695168939502708)
    (Row.mk 15841 24576 3301 5120 36952638153 10000000000 1586008911591932440296162700) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C06
end
