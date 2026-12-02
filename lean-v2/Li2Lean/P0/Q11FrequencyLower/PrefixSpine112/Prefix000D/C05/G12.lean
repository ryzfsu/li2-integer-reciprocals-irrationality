/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 6241 10240 74911 122880 873108081 250000000 37223297517566752847501263404)
    (Row.mk 74911 122880 7493 12288 873108081 250000000 3722700636278724669148604809)
    (Row.mk 7493 12288 24983 40960 873108081 250000000 12410238389496078613007007300)
    (Row.mk 24983 40960 9371 15360 1747605453 500000000 4654302991835191192083915088)
    (Row.mk 9371 15360 74987 122880 1747605453 500000000 37238132661378932200619026476)
    (Row.mk 74987 122880 12501 20480 1747605453 500000000 6206973558098707236532261242) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C05
end
