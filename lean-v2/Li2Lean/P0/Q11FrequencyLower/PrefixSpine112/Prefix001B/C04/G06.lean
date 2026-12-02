/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 13603 20480 81637 122880 3806832947 1000000000 38533843084700916771055878064)
    (Row.mk 81637 122880 10207 15360 3806832947 1000000000 4817192330501994694986409642)
    (Row.mk 10207 15360 5445 8192 3806832947 1000000000 2569415611180514507798462957)
    (Row.mk 5445 8192 40847 61440 9523473257 2500000000 19272464827893221583810868668)
    (Row.mk 40847 61440 81713 122880 9523473257 2500000000 38548625108262376409369371020)
    (Row.mk 81713 122880 6811 10240 9523473257 2500000000 3212693377095479626168621118) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C04
end
