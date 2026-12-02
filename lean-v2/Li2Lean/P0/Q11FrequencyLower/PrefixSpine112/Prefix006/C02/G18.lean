/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 25041 20480 30053 24576 59200420409 10000000000 10341867395459410723146930837)
    (Row.mk 30053 24576 37571 30720 59200420409 10000000000 12928237248141623107378514336)
    (Row.mk 37571 30720 50101 40960 59200420409 10000000000 17238853664364287198248228112)
    (Row.mk 50101 40960 75161 61440 59210401021 10000000000 25860086489439624981386957898)
    (Row.mk 75161 61440 150341 122880 59210401021 10000000000 51723784949928745509540635753)
    (Row.mk 150341 122880 1253 1024 59210401021 10000000000 431061640885370294465747226) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C02
end
