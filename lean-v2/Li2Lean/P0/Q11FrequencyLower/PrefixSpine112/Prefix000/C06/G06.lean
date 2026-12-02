/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 2143 4096 64309 122880 29289803181 10000000000 35147233625117464308088333789)
    (Row.mk 64309 122880 8041 15360 29289803181 10000000000 4393870814470591054999584005)
    (Row.mk 8041 15360 21449 40960 29289803181 10000000000 11718233119822882930917281505)
    (Row.mk 21449 40960 32183 61440 14661811771 5000000000 17579216078122088791517946855)
    (Row.mk 32183 61440 12877 24576 14661811771 5000000000 7032432981221252098063522749)
    (Row.mk 12877 24576 5367 10240 14661811771 5000000000 2930491467422486388376794480) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C06
end
