/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 2183 2048 130999 122880 27535520063 5000000000 48038586459001027663583912408)
    (Row.mk 130999 122880 65509 61440 27535520063 5000000000 24021107590568821088737736281)
    (Row.mk 65509 61440 43679 40960 27535520063 5000000000 16015281294962335870656412474)
    (Row.mk 43679 40960 8191 7680 55085358709 10000000000 3003092035640830611932475813)
    (Row.mk 8191 7680 26215 24576 55085358709 10000000000 9610620247448130651753350306)
    (Row.mk 26215 24576 21849 20480 55085358709 10000000000 8009454980975543546839252082) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C00
end
