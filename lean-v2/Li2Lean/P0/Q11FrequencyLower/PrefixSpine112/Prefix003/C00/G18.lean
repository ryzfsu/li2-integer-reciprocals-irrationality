/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 17593 20480 105577 122880 23750206067 5000000000 43165026552432725007009911347)
    (Row.mk 105577 122880 26399 30720 23750206067 5000000000 10792171049255961504507870474)
    (Row.mk 26399 30720 7041 8192 23750206067 5000000000 2878156121084714646629977535)
    (Row.mk 7041 8192 52817 61440 5940007253 1250000000 21587999705089893551205345956)
    (Row.mk 52817 61440 105653 122880 5940007253 1250000000 43179656978757487051055215174)
    (Row.mk 105653 122880 4403 5120 5940007253 1250000000 1799304771750427339312466347) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C00
end
