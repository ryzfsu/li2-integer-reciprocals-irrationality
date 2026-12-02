/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 51 64 97939 122880 22376919719 5000000000 41692527654168909743447354134)
    (Row.mk 97939 122880 48979 61440 22376919719 5000000000 20848098017158921322613733718)
    (Row.mk 48979 61440 32659 40960 22376919719 5000000000 13899954795447172304535667711)
    (Row.mk 32659 40960 24499 30720 44775191633 10000000000 10425883177561838615736416599)
    (Row.mk 24499 30720 19603 24576 44775191633 10000000000 8341440201208554907913982003)
    (Row.mk 19603 24576 16339 20480 44775191633 10000000000 6951811545622532287166027082) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C00
end
