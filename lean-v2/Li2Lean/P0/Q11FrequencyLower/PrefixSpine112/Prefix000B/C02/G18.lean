/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 11057 20480 66361 122880 6094604867 2000000000 35550117594337029956854134512)
    (Row.mk 66361 122880 3319 6144 6094604867 2000000000 1777692275009092344146688585)
    (Row.mk 3319 6144 22133 40960 6094604867 2000000000 11852524453553707708076087594)
    (Row.mk 22133 40960 33209 61440 15252509853 5000000000 17780650587894562786023837179)
    (Row.mk 33209 61440 66437 122880 15252509853 5000000000 35565028945580114962530887742)
    (Row.mk 66437 122880 2769 5120 15252509853 5000000000 1482031527918681078335537085) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C02
end
