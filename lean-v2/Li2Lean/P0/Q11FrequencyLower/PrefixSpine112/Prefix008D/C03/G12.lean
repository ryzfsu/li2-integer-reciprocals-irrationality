/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 15893 10240 38147 24576 3017049811 500000000 11874763911231165645499021524)
    (Row.mk 38147 24576 95377 61440 3017049811 500000000 29688702995529945301698744864)
    (Row.mk 95377 61440 63591 40960 3017049811 500000000 19793664138741592668926046505)
    (Row.mk 63591 40960 23849 15360 12067775011 2000000000 7423072353956531872208607226)
    (Row.mk 23849 15360 190811 122880 12067775011 2000000000 59388165237344085625073140043)
    (Row.mk 190811 122880 6361 4096 12067775011 2000000000 1979725054443401120903306937) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008D.C03
end
