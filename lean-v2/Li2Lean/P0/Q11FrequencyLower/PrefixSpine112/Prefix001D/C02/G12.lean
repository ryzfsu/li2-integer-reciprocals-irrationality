/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 7343 10240 17627 24576 40877995921 10000000000 7959142534513997620239203760)
    (Row.mk 17627 24576 44077 61440 40877995921 10000000000 19899698310330832297351222288)
    (Row.mk 44077 61440 29391 40960 40877995921 10000000000 13267693512137374437283609972)
    (Row.mk 29391 40960 689 960 5112718569 1250000000 310990347029924557059067745)
    (Row.mk 689 960 88211 122880 5112718569 1250000000 39810448270925300218433362172)
    (Row.mk 88211 122880 2941 4096 5112718569 1250000000 1327137736323532210146636760) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C02
end
