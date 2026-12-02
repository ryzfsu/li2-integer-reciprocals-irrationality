/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 18657 20480 111961 122880 49624692359 10000000000 44392607990726146494417384974)
    (Row.mk 111961 122880 5599 6144 49624692359 10000000000 2219812873434623924440274917)
    (Row.mk 5599 6144 37333 40960 49624692359 10000000000 14799968974453100872285861553)
    (Row.mk 37333 40960 56009 61440 49642974989 10000000000 22201778177366181861161262054)
    (Row.mk 56009 61440 112037 122880 49642974989 10000000000 44407205762817404723817533396)
    (Row.mk 112037 122880 4669 5120 49642974989 10000000000 1850452297817506942318719409) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C06
end
