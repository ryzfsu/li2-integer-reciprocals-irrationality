/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 33591 20480 40313 24576 12084060667 2000000000 12283312092530732114039135360)
    (Row.mk 40313 24576 12599 7680 12084060667 2000000000 3838758851231005609663169365)
    (Row.mk 12599 7680 67201 40960 12084060667 2000000000 20474574255979704085143254067)
    (Row.mk 67201 40960 100811 61440 30211231231 5000000000 30713651953692133530780351760)
    (Row.mk 100811 61440 201641 122880 30211231231 5000000000 61430885038033092799266944865)
    (Row.mk 201641 122880 3361 2048 30211231231 5000000000 1023907769331452128871255639) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C03
end
