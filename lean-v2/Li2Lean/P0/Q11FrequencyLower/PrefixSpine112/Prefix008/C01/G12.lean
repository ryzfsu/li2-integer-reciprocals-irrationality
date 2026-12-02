/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 2981 2048 178879 122880 30929014231 5000000000 57133910377676198634590154854)
    (Row.mk 178879 122880 89449 61440 30929014231 5000000000 28568751626169799830673863081)
    (Row.mk 89449 61440 59639 40960 30929014231 5000000000 19047032038690984359559967976)
    (Row.mk 59639 40960 22367 15360 12371177131 2000000000 7143086121109790063063703787)
    (Row.mk 22367 15360 35791 24576 12371177131 2000000000 11429656362151552606408598668)
    (Row.mk 35791 24576 29829 20480 12371177131 2000000000 9525312440285556871656349880) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C01
end
