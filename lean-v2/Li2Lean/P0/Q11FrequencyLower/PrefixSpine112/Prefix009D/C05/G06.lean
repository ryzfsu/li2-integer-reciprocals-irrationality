/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 34351 20480 41225 24576 30314704633 5000000000 12455157847854490091721293868)
    (Row.mk 41225 24576 3221 1920 30314704633 5000000000 973115130121635348258371741)
    (Row.mk 3221 1920 68721 40960 30314704633 5000000000 20760982469285554830191518052)
    (Row.mk 68721 40960 103091 61440 60632441921 10000000000 31143263239744956013595044562)
    (Row.mk 103091 61440 206201 122880 60632441921 10000000000 62290105542685859523022047393)
    (Row.mk 206201 122880 3437 2048 60632441921 10000000000 1038228076624099354416356982) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C05
end
