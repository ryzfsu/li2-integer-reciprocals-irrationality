/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 1309 2048 78559 122880 7332382343 2000000000 37934684624177944612577653613)
    (Row.mk 78559 122880 39289 61440 7332382343 2000000000 18969193046357011130709927423)
    (Row.mk 39289 61440 26199 40960 7332382343 2000000000 12647362507970750810181967308)
    (Row.mk 26199 40960 9827 15360 36688433523 10000000000 4743223614722945188520586606)
    (Row.mk 9827 15360 15727 24576 36688433523 10000000000 7589898054867774301901992946)
    (Row.mk 15727 24576 13109 20480 36688433523 10000000000 6325531932264850013180012177) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C05
end
