/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 33629 20480 201793 122880 30214508199 5000000000 61459533766740367801986253210)
    (Row.mk 201793 122880 50453 30720 30214508199 5000000000 15365778704572852580691888159)
    (Row.mk 50453 30720 67277 40960 30214508199 5000000000 20488898620353830038677239340)
    (Row.mk 67277 40960 20185 12288 7553903297 1250000000 6147027689505214182606594209)
    (Row.mk 20185 12288 201869 122880 7553903297 1250000000 61473857920264899735805190856)
    (Row.mk 201869 122880 2103 1280 7553903297 1250000000 640389988923971851738954557) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C03
end
