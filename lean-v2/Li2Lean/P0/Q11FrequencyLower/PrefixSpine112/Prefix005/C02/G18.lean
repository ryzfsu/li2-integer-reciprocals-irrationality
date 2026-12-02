/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 22609 20480 135673 122880 56205086641 10000000000 48930708028235672453650418293)
    (Row.mk 135673 122880 33923 30720 56205086641 10000000000 12233583087395730062465087359)
    (Row.mk 33923 30720 45237 40960 56205086641 10000000000 16312652217843448359821706533)
    (Row.mk 45237 40960 13573 12288 5621841191 1000000000 4894158094008181250498954190)
    (Row.mk 13573 12288 135749 122880 5621841191 1000000000 48945205209241186925461058195)
    (Row.mk 135749 122880 5657 5120 5621841191 1000000000 2039534560875513815702258818) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C02
end
