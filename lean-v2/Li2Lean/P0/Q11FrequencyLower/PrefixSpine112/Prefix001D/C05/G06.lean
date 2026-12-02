/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 2979 4096 89389 122880 8279425737 2000000000 40038784283152387951651531358)
    (Row.mk 89389 122880 1397 1920 8279425737 2000000000 625663533059831932096542318)
    (Row.mk 1397 1920 29809 40960 8279425737 2000000000 13348715972250091878044897793)
    (Row.mk 29809 40960 44723 61440 41420556251 10000000000 20024914842962120938951978722)
    (Row.mk 44723 61440 17893 24576 41420556251 10000000000 8010702284671979415237368640)
    (Row.mk 17893 24576 7457 10240 41420556251 10000000000 3338099427422166052131959815) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C05
end
