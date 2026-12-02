/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1229 1280 118003 122880 10299257451 2000000000 45551997335072035794874797776)
    (Row.mk 118003 122880 59011 61440 10299257451 2000000000 22777819841731951701397889661)
    (Row.mk 59011 61440 39347 40960 10299257451 2000000000 15186427336763426117824896866)
    (Row.mk 39347 40960 5903 6144 10302661807 2000000000 2278146215777816626060563342)
    (Row.mk 5903 6144 118079 122880 10302661807 2000000000 45566566599267236096067192155)
    (Row.mk 118079 122880 19683 20480 10302661807 2000000000 7595034810238026264093940191) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C04
end
