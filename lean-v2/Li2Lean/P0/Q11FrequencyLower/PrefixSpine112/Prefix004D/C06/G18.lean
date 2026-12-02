/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 4461 4096 133849 122880 55772227451 10000000000 48582691572973984844531631102)
    (Row.mk 133849 122880 33467 30720 55772227451 10000000000 12146579395720237178808888564)
    (Row.mk 33467 30720 44629 40960 55772227451 10000000000 16196647858337169994657525521)
    (Row.mk 44629 40960 66953 61440 10895692 1953125 24296784774684824005174937129)
    (Row.mk 66953 61440 26785 24576 10895692 1953125 9719439101191868189365593147)
    (Row.mk 26785 24576 5581 5120 10895692 1953125 2025034226866023572466065285) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C06
end
