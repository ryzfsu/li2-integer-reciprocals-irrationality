/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 3133 2048 187999 122880 605012449 100000000 58857270348334283900235120036)
    (Row.mk 187999 122880 94009 61440 605012449 100000000 29430429102161424446490390622)
    (Row.mk 94009 61440 62679 40960 605012449 100000000 19621482016771192226839252798)
    (Row.mk 62679 40960 23507 15360 60496484967 10000000000 7358504235788536910689326952)
    (Row.mk 23507 15360 37615 24576 60496484967 10000000000 11774324342461766455984792193)
    (Row.mk 37615 24576 31349 20480 60496484967 10000000000 9812534921386169130853813578) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C05
end
