/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 11599 10240 139207 122880 28503948173 5000000000 49604536458565654058415594857)
    (Row.mk 139207 122880 69613 61440 28503948173 5000000000 24804078804423082477751512789)
    (Row.mk 69613 61440 9283 8192 28503948173 5000000000 3307451916161752585735677747)
    (Row.mk 9283 8192 17 15 57020452689 10000000000 6056567365638388932669616)
    (Row.mk 17 15 139283 122880 57020452689 10000000000 49619020959500000508838409754)
    (Row.mk 139283 122880 23217 20480 57020452689 10000000000 8270440340500149720259522500) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C02
end
