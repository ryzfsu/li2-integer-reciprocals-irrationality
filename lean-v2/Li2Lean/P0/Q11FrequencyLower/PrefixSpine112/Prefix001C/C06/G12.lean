/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 7191 10240 86311 122880 626717921 156250000 39441901696448503324117211988)
    (Row.mk 86311 122880 8633 12288 626717921 156250000 3944558879162730034668023071)
    (Row.mk 8633 12288 28783 40960 626717921 156250000 13149758617862265099007969524)
    (Row.mk 28783 40960 2699 3840 40134184797 10000000000 1232905090073009427114852810)
    (Row.mk 2699 3840 86387 122880 40134184797 10000000000 39456649877885129386089676646)
    (Row.mk 86387 122880 14401 20480 40134184797 10000000000 6576722806707097469399084285) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C06
end
