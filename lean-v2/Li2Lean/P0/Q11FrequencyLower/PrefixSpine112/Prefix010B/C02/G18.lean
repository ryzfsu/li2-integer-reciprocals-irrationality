/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 35377 20480 212281 122880 61004283191 10000000000 63434980296901750264357830694)
    (Row.mk 212281 122880 10615 6144 61004283191 10000000000 3171927836253234798969217073)
    (Row.mk 10615 6144 70773 40960 61004283191 10000000000 21147377715080567809090708979)
    (Row.mk 70773 40960 106169 61440 30504073923 5000000000 31722854778717061552288613280)
    (Row.mk 106169 61440 212357 122880 30504073923 5000000000 63449285961643305200350061805)
    (Row.mk 212357 122880 8849 5120 30504073923 5000000000 2643869264911274983175991466) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C02
end
