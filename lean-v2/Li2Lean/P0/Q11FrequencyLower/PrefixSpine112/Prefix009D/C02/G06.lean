/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 34123 20480 204757 122880 15139875429 2500000000 62018072590793359226539225218)
    (Row.mk 204757 122880 25597 15360 15139875429 2500000000 7752706536355790747074054861)
    (Row.mk 25597 15360 13653 8192 15139875429 2500000000 4135015465490228768541105254)
    (Row.mk 13653 8192 102407 61440 60562300857 10000000000 31014405832658077714846155617)
    (Row.mk 102407 61440 204833 122880 60562300857 10000000000 62032391339735976884849860487)
    (Row.mk 204833 122880 17071 10240 60562300857 10000000000 5169664250467864562680883245) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C02
end
