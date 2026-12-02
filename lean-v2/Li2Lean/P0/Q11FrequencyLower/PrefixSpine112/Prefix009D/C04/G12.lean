/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 17147 10240 205783 122880 15152852527 2500000000 62211364201116109428033417060)
    (Row.mk 205783 122880 102901 61440 15152852527 2500000000 31107471720900639429510668745)
    (Row.mk 102901 61440 68607 40960 15152852527 2500000000 20739507558006663818693441684)
    (Row.mk 68607 40960 2573 1536 60614386369 10000000000 777776273722171353494355788)
    (Row.mk 2573 1536 205859 122880 60614386369 10000000000 62225681113063890050147774478)
    (Row.mk 205859 122880 34313 20480 60614386369 10000000000 10371543386648666191513979485) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C04
end
