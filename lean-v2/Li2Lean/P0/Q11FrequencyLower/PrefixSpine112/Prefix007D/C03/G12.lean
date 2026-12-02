/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 14677 10240 176143 122880 12379881967 2000000000 56616421259090844505339602784)
    (Row.mk 176143 122880 88081 61440 12379881967 2000000000 28310007864737090291368848811)
    (Row.mk 88081 61440 58727 40960 12379881967 2000000000 18874536729541676992333029283)
    (Row.mk 58727 40960 4405 3072 1547490831 250000000 1415680115913638366559469979)
    (Row.mk 4405 3072 176219 122880 1547490831 250000000 56630799073237830063393254404)
    (Row.mk 176219 122880 29373 20480 1547490831 250000000 9439065583117342509166494409) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C03
end
