/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 10079 10240 120967 122880 13091441611 2500000000 46119946127681205861587005181)
    (Row.mk 120967 122880 60493 61440 13091441611 2500000000 23061792586677607840923277191)
    (Row.mk 60493 61440 8067 8192 13091441611 2500000000 3075148279883373832820434988)
    (Row.mk 8067 8192 1891 1920 2619108731 500000000 720794737537067166338534388)
    (Row.mk 1891 1920 121043 122880 2619108731 500000000 46134502185725204915071436140)
    (Row.mk 121043 122880 20177 20480 2619108731 500000000 7689690191385706749126616017) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C02
end
