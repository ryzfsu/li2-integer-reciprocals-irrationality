/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 21773 20480 130657 122880 27492438479 5000000000 47973266311565664184567635253)
    (Row.mk 130657 122880 32669 30720 27492438479 5000000000 11994223841346644882877315087)
    (Row.mk 32669 30720 8713 8192 27492438479 5000000000 3198701626716336107973250398)
    (Row.mk 8713 8192 65357 61440 54999267423 10000000000 23992076708822619693870210227)
    (Row.mk 65357 61440 130733 122880 54999267423 10000000000 47987782416091360486402320577)
    (Row.mk 130733 122880 681 640 54999267423 10000000000 249955267687956204573539278) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C07
end
