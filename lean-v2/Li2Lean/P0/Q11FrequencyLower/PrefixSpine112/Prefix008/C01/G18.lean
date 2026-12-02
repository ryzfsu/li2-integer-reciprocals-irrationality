/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 29829 20480 178993 122880 61853682709 10000000000 57155467461747115142473878881)
    (Row.mk 178993 122880 44753 30720 61853682709 10000000000 14289765067715286072429706951)
    (Row.mk 44753 30720 59677 40960 61853682709 10000000000 19054217689685829222566560400)
    (Row.mk 59677 40960 17905 12288 30925709513 5000000000 5716624585633820374857002238)
    (Row.mk 17905 12288 179069 122880 30925709513 5000000000 57169838632705350480778825699)
    (Row.mk 179069 122880 3731 2560 30925709513 5000000000 1191113154128353860192477783) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C01
end
