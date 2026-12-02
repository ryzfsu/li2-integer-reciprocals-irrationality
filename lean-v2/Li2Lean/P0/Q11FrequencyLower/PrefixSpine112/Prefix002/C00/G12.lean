/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 7571 10240 90871 122880 21000763023 5000000000 40325872530813221194369513268)
    (Row.mk 90871 122880 9089 12288 21000763023 5000000000 4032955191258757707002516696)
    (Row.mk 9089 12288 30303 40960 21000763023 5000000000 13444410421093151469027114571)
    (Row.mk 30303 40960 5683 7680 42024577487 10000000000 2521056911431084925950560040)
    (Row.mk 5683 7680 90947 122880 42024577487 10000000000 40340589871449792729194022097)
    (Row.mk 90947 122880 15161 20480 42024577487 10000000000 6724044854824209235075135834) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C00
end
