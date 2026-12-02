/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 5823 10240 13979 24576 32389046659 10000000000 7248548466210508122066160014)
    (Row.mk 13979 24576 34957 61440 32389046659 10000000000 18123231019016996074766234472)
    (Row.mk 34957 61440 23311 40960 32389046659 10000000000 12083393900733710639764512424)
    (Row.mk 23311 40960 1093 1920 32418957491 10000000000 566467208180736534593623256)
    (Row.mk 1093 1920 69971 122880 32418957491 10000000000 36257620902145183768622421633)
    (Row.mk 69971 122880 2333 4096 32418957491 10000000000 1208711347931614525393462298) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C02
end
