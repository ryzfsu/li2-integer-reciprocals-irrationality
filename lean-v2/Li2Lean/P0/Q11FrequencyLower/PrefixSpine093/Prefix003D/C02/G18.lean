/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 19569 20480 117433 122880 6415677399 1250000000 45442716829640311723178802967)
    (Row.mk 117433 122880 29363 30720 6415677399 1250000000 11361589956852565765062755028)
    (Row.mk 29363 30720 39157 40960 6415677399 1250000000 15150000934486259622037874218)
    (Row.mk 39157 40960 11749 12288 10268511843 2000000000 4545364575779108186832082561)
    (Row.mk 11749 12288 117509 122880 10268511843 2000000000 45457288690412393089097672985)
    (Row.mk 117509 122880 4897 5120 10268511843 2000000000 1894205483388663826918676960) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C02
end
