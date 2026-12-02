/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 14059 20480 84373 122880 4909571897 1250000000 39065641773972680935547871032)
    (Row.mk 84373 122880 10549 15360 4909571897 1250000000 4883666538387715342347050055)
    (Row.mk 10549 15360 28137 40960 4909571897 1250000000 13024340935347478757926959965)
    (Row.mk 28137 40960 8443 12288 39301346869 10000000000 3907671327080450802481480444)
    (Row.mk 8443 12288 84449 122880 39301346869 10000000000 39080403701397620727559437362)
    (Row.mk 84449 122880 7039 10240 39301346869 10000000000 3257007841485954447581520250) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C02
end
