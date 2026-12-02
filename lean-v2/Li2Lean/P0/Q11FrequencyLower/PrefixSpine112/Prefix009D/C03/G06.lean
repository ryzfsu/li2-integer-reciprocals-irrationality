/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 34199 20480 205213 122880 1893193041 312500000 62103983036397814568173621467)
    (Row.mk 205213 122880 12827 7680 1893193041 312500000 3881722658234860666103476279)
    (Row.mk 12827 7680 68417 40960 1893193041 312500000 20703714006202426561952104190)
    (Row.mk 68417 40960 20527 12288 30292528343 5000000000 6211472149694781294811141604)
    (Row.mk 20527 12288 205289 122880 30292528343 5000000000 62118300966780841397134396743)
    (Row.mk 205289 122880 17109 10240 30292528343 5000000000 5176823369008986303593099386) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C03
end
