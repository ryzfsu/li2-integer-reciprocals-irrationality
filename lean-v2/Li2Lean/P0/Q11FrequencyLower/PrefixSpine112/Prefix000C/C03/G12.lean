/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 5861 10240 70351 122880 6525510577 2000000000 36332003508471250536372762850)
    (Row.mk 70351 122880 7037 12288 6525510577 2000000000 3633572219153520853192225050)
    (Row.mk 7037 12288 23463 40960 6525510577 2000000000 12113146944033201832681835521)
    (Row.mk 23463 40960 8801 15360 16328621079 5000000000 4542894928772185891223239967)
    (Row.mk 8801 15360 70427 122880 16328621079 5000000000 36346877985781893634419627070)
    (Row.mk 70427 122880 11741 20480 16328621079 5000000000 6058432749820976622402474327) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C03
end
