/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 6817 4096 204529 122880 12109681519 2000000000 61975115523041557619223126302)
    (Row.mk 204529 122880 51137 30720 12109681519 2000000000 15494673831440097319526715600)
    (Row.mk 51137 30720 68189 40960 12109681519 2000000000 20660758373305192734843591164)
    (Row.mk 68189 40960 102293 61440 60551165673 10000000000 30992927452754304047809029485)
    (Row.mk 102293 61440 40921 24576 60551165673 10000000000 12397886936508192460443912895)
    (Row.mk 40921 24576 4263 2560 60551165673 10000000000 1291521134396127579771162664) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C01
end
