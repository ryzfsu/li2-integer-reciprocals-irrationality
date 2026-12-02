/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 9053 10240 21731 24576 48543679569 10000000000 8751447776204003514049696936)
    (Row.mk 21731 24576 54337 61440 48543679569 10000000000 21880446251159278910618436011)
    (Row.mk 54337 61440 36231 40960 48543679569 10000000000 14588182033095975529133328322)
    (Row.mk 36231 40960 13589 15360 3035166427 625000000 5471024958991777072381610014)
    (Row.mk 13589 15360 108731 122880 3035166427 625000000 43771853220263518431757885503)
    (Row.mk 108731 122880 3625 4096 3035166427 625000000 1459183558142730690240808284) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C07
end
