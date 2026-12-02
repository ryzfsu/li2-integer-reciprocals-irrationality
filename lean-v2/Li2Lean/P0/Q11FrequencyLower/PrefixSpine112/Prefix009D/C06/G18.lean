/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 6893 4096 206809 122880 2426656229 400000000 62404631118748580303431969318)
    (Row.mk 206809 122880 51707 30720 2426656229 400000000 15602052476081866403399551110)
    (Row.mk 51707 30720 68949 40960 2426656229 400000000 20803929560506102606064252247)
    (Row.mk 68949 40960 103433 61440 60669547431 10000000000 31207683725161274890009284411)
    (Row.mk 103433 61440 41377 24576 60669547431 10000000000 12483789242148326805518711809)
    (Row.mk 41377 24576 8621 5120 60669547431 10000000000 2600938540115708448135349356) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C06
end
