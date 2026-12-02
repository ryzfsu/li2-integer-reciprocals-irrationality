/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 13831 20480 16601 24576 38677205133 10000000000 7759966581849519187057495309)
    (Row.mk 16601 24576 5189 7680 38677205133 10000000000 2425220370602351627363019925)
    (Row.mk 5189 7680 27681 40960 38677205133 10000000000 12935739638377309388489112790)
    (Row.mk 27681 40960 41531 61440 19351183313 5000000000 19405455932870231823500709738)
    (Row.mk 41531 61440 83081 122880 19351183313 5000000000 38814604781473189926049911795)
    (Row.mk 83081 122880 1385 2048 19351183313 5000000000 646971627705667676051535570) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C07
end
