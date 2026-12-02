/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 6703 4096 201109 122880 30201748813 5000000000 61330610049805608871843875453)
    (Row.mk 201109 122880 25141 15360 30201748813 5000000000 7666773927312054988498139241)
    (Row.mk 25141 15360 67049 40960 30201748813 5000000000 20445924259450273150726855212)
    (Row.mk 67049 40960 100583 61440 30202776181 5000000000 30670677064685147614638212861)
    (Row.mk 100583 61440 40237 24576 30202776181 5000000000 12268987094311282919774625316)
    (Row.mk 40237 24576 16767 10240 30202776181 5000000000 5112376400409227046286181338) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C02
end
