/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 807 512 193699 122880 60277969343 10000000000 59933186739536025266815380005)
    (Row.mk 193699 122880 96859 61440 60277969343 10000000000 29968385838098849301485908370)
    (Row.mk 96859 61440 64579 40960 60277969343 10000000000 19980118867796778491841839811)
    (Row.mk 64579 40960 48439 30720 60277577371 10000000000 14985985380278908690516675513)
    (Row.mk 48439 30720 38755 24576 60277577371 10000000000 11989505285875058985864353548)
    (Row.mk 38755 24576 32299 20480 60277577371 10000000000 9991851888028502338879805598) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C02
end
