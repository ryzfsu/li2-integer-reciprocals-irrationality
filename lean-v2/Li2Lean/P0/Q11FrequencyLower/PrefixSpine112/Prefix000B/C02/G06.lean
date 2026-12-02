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

theorem g06 : chainSix packedCoefficients
    (Row.mk 11019 20480 66133 122880 7586155803 2500000000 35505379180485488273340236482)
    (Row.mk 66133 122880 8269 15360 7586155803 2500000000 4438638453978982010304410414)
    (Row.mk 8269 15360 22057 40960 7586155803 2500000000 11837612012546999721415609120)
    (Row.mk 22057 40960 6619 12288 3037678721 1000000000 3551656439792725853875387877)
    (Row.mk 6619 12288 66209 122880 3037678721 1000000000 35520292712704969029695345934)
    (Row.mk 66209 122880 5519 10240 3037678721 1000000000 2960335081832371605667106604) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C02
end
