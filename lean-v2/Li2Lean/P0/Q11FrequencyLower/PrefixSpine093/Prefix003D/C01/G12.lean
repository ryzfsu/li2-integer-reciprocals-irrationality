/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 9737 10240 116863 122880 51153368263 10000000000 45333416770099541212472914124)
    (Row.mk 116863 122880 58441 61440 51153368263 10000000000 22668530210974807155655947622)
    (Row.mk 58441 61440 38967 40960 51153368263 10000000000 15113568017306924515598270081)
    (Row.mk 38967 40960 2923 3072 2558531331 500000000 1133608691500457328436405929)
    (Row.mk 2923 3072 116939 122880 2558531331 500000000 45347991246247445575087443479)
    (Row.mk 116939 122880 19493 20480 2558531331 500000000 7558605801768916937575909401) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C01
end
