/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 27359 20480 164173 122880 7646790747 1250000000 54349578927470307790415072324)
    (Row.mk 164173 122880 5131 3840 7646790747 1250000000 1698536903866828666889631320)
    (Row.mk 5131 3840 54737 40960 7646790747 1250000000 18118927635769813313408548655)
    (Row.mk 54737 40960 16423 12288 6118028829 1000000000 5436038487818559960156256269)
    (Row.mk 16423 12288 164249 122880 6118028829 1000000000 54363986836369519658530311169)
    (Row.mk 164249 122880 13689 10240 6118028829 1000000000 4530632398488643563965573120) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C01
end
