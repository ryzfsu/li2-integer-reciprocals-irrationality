/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 28461 20480 34157 24576 7715169947 1250000000 11120464834081822522638481547)
    (Row.mk 34157 24576 42701 30720 7715169947 1250000000 13901480473957683509308643067)
    (Row.mk 42701 30720 56941 40960 7715169947 1250000000 18536506536464682773586173979)
    (Row.mk 56941 40960 85421 61440 7715583937 1250000000 27806558655550678435021067691)
    (Row.mk 85421 61440 170861 122880 7715583937 1250000000 55616715000954960488292031596)
    (Row.mk 170861 122880 89 64 7715583937 1250000000 28968912853623520508251831) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C07
end
