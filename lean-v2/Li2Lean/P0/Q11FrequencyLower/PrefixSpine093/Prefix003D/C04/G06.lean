/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 19683 20480 118117 122880 5153031901 1000000000 45573851102044263810378468443)
    (Row.mk 118117 122880 14767 15360 5153031901 1000000000 5697186665140089989380380741)
    (Row.mk 14767 15360 7877 8192 5153031901 1000000000 3038742367910845957242583219)
    (Row.mk 7877 8192 59087 61440 51547317171 10000000000 22792388847337666960246543373)
    (Row.mk 59087 61440 118193 122880 51547317171 10000000000 45588419849163813699875491407)
    (Row.mk 118193 122880 9851 10240 51547317171 10000000000 3799338498511107259724395198) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C04
end
