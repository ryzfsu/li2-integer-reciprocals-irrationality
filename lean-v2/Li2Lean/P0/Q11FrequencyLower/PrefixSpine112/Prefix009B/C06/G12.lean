/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 3323 2048 199399 122880 15087081133 2500000000 61008250486926240484279695564)
    (Row.mk 199399 122880 99709 61440 15087081133 2500000000 30505916328640913277026261794)
    (Row.mk 99709 61440 66479 40960 15087081133 2500000000 20338471606220052143585644273)
    (Row.mk 66479 40960 6233 3840 12069990481 2000000000 1906843655345712848813579185)
    (Row.mk 6233 3840 39895 24576 12069990481 2000000000 12204515822898274284064537463)
    (Row.mk 39895 24576 33249 20480 12069990481 2000000000 10171026874824569583827824581) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C06
end
