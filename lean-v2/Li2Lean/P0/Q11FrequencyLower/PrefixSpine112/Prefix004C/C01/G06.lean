/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 21279 20480 127693 122880 54220126721 10000000000 47406905089169143790428078056)
    (Row.mk 127693 122880 3991 3840 54220126721 10000000000 1481579283602331226103595281)
    (Row.mk 3991 3840 42577 40960 54220126721 10000000000 15804723014082672646174016604)
    (Row.mk 42577 40960 12775 12288 10847027377 2000000000 4741780099009379615572495211)
    (Row.mk 12775 12288 127769 122880 10847027377 2000000000 47421432918816328772635680559)
    (Row.mk 127769 122880 10649 10240 10847027377 2000000000 3952088735701667442128709597) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C01
end
