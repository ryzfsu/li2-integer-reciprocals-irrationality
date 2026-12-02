/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 3617 2560 34727 24576 61851962577 10000000000 11228370344746814312145379089)
    (Row.mk 34727 24576 86827 61440 61851962577 10000000000 28072723847899683894284023406)
    (Row.mk 86827 61440 57891 40960 61851962577 10000000000 18716347885448312372959704624)
    (Row.mk 57891 40960 43423 30720 15463449209 2500000000 14038159901343248172013203343)
    (Row.mk 43423 30720 173711 122880 15463449209 2500000000 56156235542885747058523998172)
    (Row.mk 173711 122880 5791 4096 15463449209 2500000000 1871994382296180407298598294) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C06
end
