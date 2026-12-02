/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 773 1280 74227 122880 17294613049 5000000000 37089752669617066400076636600)
    (Row.mk 74227 122880 37123 61440 17294613049 5000000000 18546731472722822921778488626)
    (Row.mk 37123 61440 4951 8192 17294613049 5000000000 2473144878755089946540705658)
    (Row.mk 4951 8192 18571 30720 8654317401 2500000000 9275220844317790325789718042)
    (Row.mk 18571 30720 74303 122880 8654317401 2500000000 37104593533292062075552305402)
    (Row.mk 74303 122880 12387 20480 8654317401 2500000000 6184717274900171085360029570) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C04
end
