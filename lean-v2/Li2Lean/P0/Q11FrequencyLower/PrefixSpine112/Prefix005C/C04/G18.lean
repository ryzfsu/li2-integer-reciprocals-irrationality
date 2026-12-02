/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 23977 20480 143881 122880 28997633459 5000000000 50494844965069979527693578448)
    (Row.mk 143881 122880 7195 6144 28997633459 5000000000 2524923105732420551332800543)
    (Row.mk 7195 6144 47973 40960 28997633459 5000000000 16834026416131424690497094677)
    (Row.mk 47973 40960 71969 61440 58006772537 10000000000 25252848183155485184322979499)
    (Row.mk 71969 61440 143957 122880 58006772537 10000000000 50509313468401900635258186701)
    (Row.mk 143957 122880 5999 5120 58006772537 10000000000 2104705439777936024980107265) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C04
end
