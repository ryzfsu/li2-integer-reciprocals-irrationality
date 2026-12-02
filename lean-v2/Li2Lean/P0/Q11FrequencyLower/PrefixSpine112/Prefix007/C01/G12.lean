/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 13689 10240 164287 122880 61186230791 10000000000 54371190714670730907827207622)
    (Row.mk 164287 122880 82153 61440 61186230791 10000000000 27187396317396532690606722762)
    (Row.mk 82153 61440 10955 8192 61186230791 10000000000 3625226302815549787520338350)
    (Row.mk 10955 8192 20543 15360 1223843069 200000000 6797749554624224393873621104)
    (Row.mk 20543 15360 164363 122880 1223843069 200000000 54385598319077229667709338807)
    (Row.mk 164363 122880 27397 20480 1223843069 200000000 9064866698081011493116266007) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C01
end
