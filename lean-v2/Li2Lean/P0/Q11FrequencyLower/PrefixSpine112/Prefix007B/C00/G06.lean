/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 27891 20480 33473 24576 30738240379 5000000000 10990907624140542367985157092)
    (Row.mk 33473 24576 20923 15360 30738240379 5000000000 6869767252339336760903256245)
    (Row.mk 20923 15360 55801 40960 30738240379 5000000000 18320579301481363576863448611)
    (Row.mk 55801 40960 83711 61440 6148126349 1000000000 27482668888946657533774446625)
    (Row.mk 83711 61440 167441 122880 6148126349 1000000000 54968937639064779755220591000)
    (Row.mk 167441 122880 2791 2048 6148126349 1000000000 916208958132681613508801533) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C00
end
