/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 2579 5120 12383 24576 13891538001 5000000000 6935301726500751470934047702)
    (Row.mk 12383 24576 30967 61440 13891538001 5000000000 17340123779958900945022286281)
    (Row.mk 30967 61440 20651 40960 13891538001 5000000000 11561328812816979376323251594)
    (Row.mk 20651 40960 15493 30720 13911199027 5000000000 8671931317029743054982225913)
    (Row.mk 15493 30720 61991 122880 13911199027 5000000000 34691464048937703290919440879)
    (Row.mk 61991 122880 2067 4096 13911199027 5000000000 1156506759364097448448609508) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C01
end
