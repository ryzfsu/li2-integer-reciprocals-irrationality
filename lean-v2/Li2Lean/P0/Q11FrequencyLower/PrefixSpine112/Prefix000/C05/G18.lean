/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 10677 20480 64081 122880 29153863809 10000000000 35102435270317933725388410152)
    (Row.mk 64081 122880 3205 6144 29153863809 10000000000 1755308436272699033659929532)
    (Row.mk 3205 6144 21373 40960 29153863809 10000000000 11703300711155582000021427380)
    (Row.mk 21373 40960 32069 61440 3648493713 1250000000 17556817747185630328165613707)
    (Row.mk 32069 61440 64157 122880 3648493713 1250000000 35117368808182549010905967227)
    (Row.mk 64157 122880 1337 2560 3648493713 1250000000 731689626560742267811569892) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C05
end
