/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 89 64 170899 122880 61727956511 10000000000 55623910345110253130360451061)
    (Row.mk 170899 122880 85459 61440 61727956511 10000000000 27813753999708270373517516960)
    (Row.mk 85459 61440 56979 40960 61727956511 10000000000 18543701880626106872929170120)
    (Row.mk 56979 40960 42739 30720 12346242903 2000000000 13908675818124472634116448968)
    (Row.mk 42739 30720 34195 24576 12346242903 2000000000 11127660178255509537809004283)
    (Row.mk 34195 24576 28499 20480 12346242903 2000000000 9273649749703264777304499675) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C00
end
