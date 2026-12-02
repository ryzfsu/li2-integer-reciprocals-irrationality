/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 4195 4096 125869 122880 53733542963 10000000000 47058144670431226317412911904)
    (Row.mk 125869 122880 1967 1920 53733542963 10000000000 735340289279556292772392253)
    (Row.mk 1967 1920 41969 40960 53733542963 10000000000 15688470779263813280299103981)
    (Row.mk 41969 40960 62963 61440 26874466101 5000000000 23534523071067633982662961878)
    (Row.mk 62963 61440 25189 24576 26874466101 5000000000 9414535985385523204994727515)
    (Row.mk 25189 24576 10497 10240 26874466101 5000000000 3923026141014417625949798236) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C05
end
