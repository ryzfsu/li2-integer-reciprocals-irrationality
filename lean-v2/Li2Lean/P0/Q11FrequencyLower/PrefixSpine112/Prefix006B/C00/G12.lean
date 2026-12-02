/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 12739 10240 152887 122880 14911152531 2500000000 52207657029385821538715143227)
    (Row.mk 152887 122880 76453 61440 14911152531 2500000000 26105633519469955836586632057)
    (Row.mk 76453 61440 10195 8192 14911152531 2500000000 3480991802277936746442525195)
    (Row.mk 10195 8192 9559 7680 59653922761 10000000000 3263655438442263191788081860)
    (Row.mk 9559 7680 152963 122880 59653922761 10000000000 52222096981664361415303255835)
    (Row.mk 152963 122880 25497 20480 59653922761 10000000000 8704284488989411921657820344) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C00
end
