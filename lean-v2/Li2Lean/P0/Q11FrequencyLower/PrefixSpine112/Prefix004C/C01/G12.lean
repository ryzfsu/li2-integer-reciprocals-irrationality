/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 10649 10240 127807 122880 54250135193 10000000000 47428696718909229901862132309)
    (Row.mk 127807 122880 63913 61440 54250135193 10000000000 23716164295144190670330692128)
    (Row.mk 63913 61440 8523 8192 54250135193 10000000000 3162397362837456868881254503)
    (Row.mk 8523 8192 15983 15360 54265121617 10000000000 5929949034466754127944491282)
    (Row.mk 15983 15360 127883 122880 54265121617 10000000000 47443224089809307988980168343)
    (Row.mk 127883 122880 21317 20480 54265121617 10000000000 7907809314132010540104276872) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C01
end
