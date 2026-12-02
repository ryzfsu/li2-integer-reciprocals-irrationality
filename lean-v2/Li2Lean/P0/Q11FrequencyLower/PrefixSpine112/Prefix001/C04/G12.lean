/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 6507 10240 78103 122880 36449066377 10000000000 37845838149472261272612902591)
    (Row.mk 78103 122880 39061 61440 36449066377 10000000000 18924770258703002039786801335)
    (Row.mk 39061 61440 26047 40960 36449066377 10000000000 12617747615912782783015047774)
    (Row.mk 26047 40960 977 1536 4559467197 1250000000 473211814256004076203113640)
    (Row.mk 977 1536 78179 122880 4559467197 1250000000 37860647395642964909252499295)
    (Row.mk 78179 122880 13033 20480 4559467197 1250000000 6310724935539547991873625860) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C04
end
