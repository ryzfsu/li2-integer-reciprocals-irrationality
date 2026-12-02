/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 503 512 120739 122880 52300015871 10000000000 46076275957068807959605589955)
    (Row.mk 120739 122880 60379 61440 52300015871 10000000000 23039957626235181623670743523)
    (Row.mk 60379 61440 40259 40960 52300015871 10000000000 15361184842344722950828018744)
    (Row.mk 40259 40960 30199 30720 52316471201 10000000000 11521798445191290283201059080)
    (Row.mk 30199 30720 24163 24576 52316471201 10000000000 9218166602733654971750781043)
    (Row.mk 24163 24576 20139 20480 52316471201 10000000000 7682412037624740535685798501) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C02
end
