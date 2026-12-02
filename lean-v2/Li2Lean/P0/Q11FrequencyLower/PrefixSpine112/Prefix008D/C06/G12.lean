/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 16007 10240 192103 122880 60300701323 10000000000 59632018080712672989150851037)
    (Row.mk 192103 122880 96061 61440 60300701323 10000000000 29817801909440365652706621013)
    (Row.mk 96061 61440 64047 40960 60300701323 10000000000 19879729849145189235402730465)
    (Row.mk 64047 40960 1201 768 6029947 1000000 372767345414868225216328335)
    (Row.mk 1201 768 192179 122880 6029947 1000000 59646360975712509712127153532)
    (Row.mk 192179 122880 32033 20480 6029947 1000000 9941657779239680289801081357) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C06
end
