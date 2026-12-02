/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 29601 20480 35525 24576 12378204371 2000000000 11379351275956150201109497820)
    (Row.mk 35525 24576 44411 30720 12378204371 2000000000 14225087495102993746139128782)
    (Row.mk 44411 30720 59221 40960 12378204371 2000000000 18967981189991971967227988409)
    (Row.mk 59221 40960 88841 61440 30945036529 5000000000 28453768574237335191436413961)
    (Row.mk 88841 61440 177701 122880 30945036529 5000000000 56911130715910334518056339222)
    (Row.mk 177701 122880 1481 1024 30945036529 5000000000 474289368935708365511093957) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C06
end
