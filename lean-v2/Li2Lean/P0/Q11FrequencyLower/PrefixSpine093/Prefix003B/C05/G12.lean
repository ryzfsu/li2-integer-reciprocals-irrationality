/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 9281 10240 111391 122880 12360301439 2500000000 44283112788891598262497920850)
    (Row.mk 111391 122880 11141 12288 12360301439 2500000000 4428676296852410096200773528)
    (Row.mk 11141 12288 37143 40960 12360301439 2500000000 14763471041561283735424630125)
    (Row.mk 37143 40960 13931 15360 6182451061 1250000000 5536757907172081497117157935)
    (Row.mk 13931 15360 111467 122880 6182451061 1250000000 44297713366608304305674027484)
    (Row.mk 111467 122880 18581 20480 6182451061 1250000000 7383560575397434545838282530) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C05
end
