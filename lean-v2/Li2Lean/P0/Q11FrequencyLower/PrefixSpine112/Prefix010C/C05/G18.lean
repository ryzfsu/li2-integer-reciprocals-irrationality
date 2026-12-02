/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 36213 20480 217297 122880 61366533059 10000000000 64378884126670368588249870549)
    (Row.mk 217297 122880 54329 30720 61366533059 10000000000 16095614623128576047610407732)
    (Row.mk 54329 30720 14489 8192 61366533059 10000000000 4292402190047894612538627717)
    (Row.mk 14489 8192 108677 61440 613708837 100000000 32194803600641992936459249821)
    (Row.mk 108677 61440 217373 122880 613708837 100000000 64393181544212276251504942795)
    (Row.mk 217373 122880 4529 2560 613708837 100000000 1341599080823011709276171929) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C05
end
