/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 1613 2048 96799 122880 5540502851 1250000000 41472373093714197901153143674)
    (Row.mk 96799 122880 48409 61440 5540502851 1250000000 20738021587531195500992952742)
    (Row.mk 48409 61440 32279 40960 5540502851 1250000000 13826571075945027144209446535)
    (Row.mk 32279 40960 12107 15360 8869127911 2000000000 5185422906504981681768103537)
    (Row.mk 12107 15360 19375 24576 8869127911 2000000000 8297410649536857716980157766)
    (Row.mk 19375 24576 16149 20480 8869127911 2000000000 6915120535795994266971313804) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C05
end
