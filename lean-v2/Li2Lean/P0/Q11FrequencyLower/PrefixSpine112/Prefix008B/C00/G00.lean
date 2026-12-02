/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 947 640 181843 122880 30824199289 5000000000 57694267948037054297059947419)
    (Row.mk 181843 122880 90931 61440 30824199289 5000000000 28848929571108150468770028019)
    (Row.mk 90931 61440 60627 40960 30824199289 5000000000 19233816775260290599866914996)
    (Row.mk 60627 40960 9095 6144 15410460721 2500000000 2885252074936637432339343110)
    (Row.mk 9095 6144 181919 122880 15410460721 2500000000 57708632661073912743491722899)
    (Row.mk 181919 122880 30323 20480 15410460721 2500000000 9618703968801057475852675372) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C00
end
