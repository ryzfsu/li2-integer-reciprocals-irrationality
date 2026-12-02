/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 28233 20480 169417 122880 61634026909 10000000000 55343256626498128112425385356)
    (Row.mk 169417 122880 42359 30720 61634026909 10000000000 13836713802951324341169411810)
    (Row.mk 42359 30720 11297 8192 61634026909 10000000000 3690030252339124019550310335)
    (Row.mk 11297 8192 84737 61440 61637958903 10000000000 27677026173172581128144414509)
    (Row.mk 84737 61440 169493 122880 61637958903 10000000000 55357650895582547994231168545)
    (Row.mk 169493 122880 7063 5120 61637958903 10000000000 2306718726366723401252378947) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C04
end
