/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 12511 10240 150151 122880 59180416553 10000000000 51687664575902872057308783265)
    (Row.mk 150151 122880 15017 12288 59180416553 10000000000 5169127667969564370320516698)
    (Row.mk 15017 12288 50063 40960 59180416553 10000000000 17231629589575598063754783216)
    (Row.mk 50063 40960 2347 1920 29595212787 5000000000 807789075671865900498367770)
    (Row.mk 2347 1920 150227 122880 29595212787 5000000000 51702112902516607258209938403)
    (Row.mk 150227 122880 25041 20480 29595212787 5000000000 8617620824546909237722670770) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C02
end
