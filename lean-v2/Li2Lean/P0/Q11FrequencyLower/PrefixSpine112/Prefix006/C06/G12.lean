/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 12663 10240 30395 24576 59493599953 10000000000 10406871933241551984116341240)
    (Row.mk 30395 24576 75997 61440 59493599953 10000000000 26018985183434867236416868984)
    (Row.mk 75997 61440 50671 40960 59493599953 10000000000 17347193684354388859632946482)
    (Row.mk 50671 40960 4751 3840 11900629651 2000000000 1626412241399720860835068052)
    (Row.mk 4751 3840 152051 122880 11900629651 2000000000 52048802382056447836597912745)
    (Row.mk 152051 122880 5069 4096 11900629651 2000000000 1735080434162077235382385141) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C06
end
