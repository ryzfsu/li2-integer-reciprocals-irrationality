/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 25497 20480 153001 122880 59663220529 10000000000 52229316871895509873075034706)
    (Row.mk 153001 122880 7651 6144 59663220529 10000000000 2611646339777222203641286154)
    (Row.mk 7651 6144 51013 40960 59663220529 10000000000 17412178901628746975078758189)
    (Row.mk 51013 40960 76529 61440 7459062929 1250000000 26120073299961933197269380905)
    (Row.mk 76529 61440 153077 122880 7459062929 1250000000 52243756480660285613455542307)
    (Row.mk 153077 122880 6379 5120 7459062929 1250000000 2176973597795769286812276266) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C00
end
