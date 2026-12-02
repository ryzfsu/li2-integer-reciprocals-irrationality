/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 3833 5120 92011 122880 8491970077 2000000000 40546580710809558736299390674)
    (Row.mk 92011 122880 9203 12288 8491970077 2000000000 4055025824258221994956740178)
    (Row.mk 9203 12288 30683 40960 8491970077 2000000000 13517978581259057004242256844)
    (Row.mk 30683 40960 23017 30720 5310327241 1250000000 10139403303600682422701582577)
    (Row.mk 23017 30720 92087 122880 5310327241 1250000000 40561290654467210663200406935)
    (Row.mk 92087 122880 15351 20480 5310327241 1250000000 6760828010663154254188355019) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C03
end
