/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 15731 20480 18881 24576 43403999503 10000000000 8201942318319643770907776313)
    (Row.mk 18881 24576 11803 15360 43403999503 10000000000 5126673166886481153258361121)
    (Row.mk 11803 15360 31481 40960 43403999503 10000000000 13672353016343991930593304952)
    (Row.mk 31481 40960 47231 61440 43426182411 10000000000 20510366366713269382356209566)
    (Row.mk 47231 61440 94481 122880 43426182411 10000000000 41024406388283475449907068455)
    (Row.mk 94481 122880 1575 2048 43426182411 10000000000 683801333560178670762896768) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C00
end
