/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 30399 20480 182413 122880 30788314779 5000000000 57801999164062793257249860104)
    (Row.mk 182413 122880 5701 3840 30788314779 5000000000 1806424688770681608719642047)
    (Row.mk 5701 3840 60817 40960 30788314779 5000000000 19269726968901796780481930305)
    (Row.mk 60817 40960 18247 12288 61568624069 10000000000 5781277176219549670239208955)
    (Row.mk 18247 12288 182489 122880 61568624069 10000000000 57816362607134096925348093091)
    (Row.mk 182489 122880 15209 10240 61568624069 10000000000 4818329453460263073295143719) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C01
end
