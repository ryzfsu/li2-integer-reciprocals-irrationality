/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 14287 20480 85741 122880 19933358843 5000000000 39331273347767836449368518170)
    (Row.mk 85741 122880 67 96 19933358843 5000000000 30730438628026737555273478)
    (Row.mk 67 96 28593 40960 19933358843 5000000000 13112883168826746131053124726)
    (Row.mk 28593 40960 42899 61440 39891110461 10000000000 19671168767797650338695063253)
    (Row.mk 42899 61440 85817 122880 39891110461 10000000000 39346025531228828566358487306)
    (Row.mk 85817 122880 7153 10240 39891110461 10000000000 3279142791115853007239893989) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C05
end
