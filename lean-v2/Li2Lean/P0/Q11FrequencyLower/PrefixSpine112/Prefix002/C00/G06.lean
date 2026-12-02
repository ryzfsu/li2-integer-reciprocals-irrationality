/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 15123 20480 90757 122880 5244422523 1250000000 40303795586958322071042753569)
    (Row.mk 90757 122880 11347 15360 5244422523 1250000000 5038434394425793120728117830)
    (Row.mk 11347 15360 6053 8192 5244422523 1250000000 2687410312848052593769912672)
    (Row.mk 6053 8192 45407 61440 20989230137 5000000000 20157417099455089292010495360)
    (Row.mk 45407 61440 90833 122880 20989230137 5000000000 40318513673983035505066187380)
    (Row.mk 90833 122880 7571 10240 20989230137 5000000000 3360182759828989832837039509) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C00
end
