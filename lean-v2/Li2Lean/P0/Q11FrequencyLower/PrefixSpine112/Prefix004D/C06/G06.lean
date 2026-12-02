/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 22267 20480 133621 122880 55717243741 10000000000 48539178066080878757277132656)
    (Row.mk 133621 122880 3341 3072 55717243741 10000000000 1213570107240387598445200550)
    (Row.mk 3341 3072 44553 40960 55717243741 10000000000 16182143498441959958047077906)
    (Row.mk 44553 40960 66839 61440 435398499 78125000 24275028341608000223991024166)
    (Row.mk 66839 61440 133697 122880 435398499 78125000 48553682853289858328293781178)
    (Row.mk 133697 122880 11143 10240 435398499 78125000 4046442417129287080980438541) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C06
end
