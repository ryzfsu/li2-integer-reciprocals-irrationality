/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 36023 20480 216157 122880 61280544963 10000000000 64164408146873945496650931528)
    (Row.mk 216157 122880 13511 7680 61280544963 10000000000 4010498935840390384719020481)
    (Row.mk 13511 7680 14413 8192 61280544963 10000000000 4278103852820124246964473617)
    (Row.mk 14413 8192 108107 61440 3830299813 625000000 32087566301721043848254656113)
    (Row.mk 108107 61440 216233 122880 3830299813 625000000 64178707406868207394501126255)
    (Row.mk 216233 122880 18021 10240 3830299813 625000000 5348523516881792647607931989) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C03
end
