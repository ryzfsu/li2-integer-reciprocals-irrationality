/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 4491 2560 215587 122880 2449532307 400000000 64057159755039203056082420985)
    (Row.mk 215587 122880 107803 61440 2449532307 400000000 32030367406856540707666011998)
    (Row.mk 107803 61440 14375 8192 2449532307 400000000 4270953990975430317972191658)
    (Row.mk 14375 8192 53911 30720 61242507981 10000000000 16016971226948905353307479411)
    (Row.mk 53911 30720 215663 122880 61242507981 10000000000 64071459943206879348084825665)
    (Row.mk 215663 122880 35947 20480 61242507981 10000000000 10679172495144421047243199190) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C02
end
