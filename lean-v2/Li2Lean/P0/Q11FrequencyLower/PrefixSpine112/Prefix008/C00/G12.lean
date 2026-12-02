/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 14867 10240 178423 122880 61873073551 10000000000 57047678101370859156199944203)
    (Row.mk 178423 122880 89221 61440 61873073551 10000000000 28525635619487627710036816987)
    (Row.mk 89221 61440 59487 40960 61873073551 10000000000 19018288121866655796362316317)
    (Row.mk 59487 40960 2231 1536 966740497 156250000 713230718515588366565012362)
    (Row.mk 2231 1536 178499 122880 966740497 156250000 57062050585918634961587204302)
    (Row.mk 178499 122880 29753 20480 966740497 156250000 9510940613269456250466309841) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C00
end
