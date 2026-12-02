/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 12159 20480 72973 122880 16983320161 5000000000 36844785535257425210810760593)
    (Row.mk 72973 122880 2281 3840 16983320161 5000000000 1151515577324789541456496317)
    (Row.mk 2281 3840 24337 40960 16983320161 5000000000 12284070457593071632513258642)
    (Row.mk 24337 40960 7303 12288 33995178067 10000000000 3685592423042758946359011423)
    (Row.mk 7303 12288 73049 122880 33995178067 10000000000 36859637047350699467485625237)
    (Row.mk 73049 122880 6089 10240 33995178067 10000000000 3071945818630070854783256670) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C01
end
