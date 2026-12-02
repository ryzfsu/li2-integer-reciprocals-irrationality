/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 13337 20480 80041 122880 7469108033 2000000000 38223287869481133634415928620)
    (Row.mk 80041 122880 4003 6144 7469108033 2000000000 1911349322907376932671190923)
    (Row.mk 4003 6144 26693 40960 7469108033 2000000000 12743561670105130279314207008)
    (Row.mk 26693 40960 40049 61440 37371590419 10000000000 19117191762997641052332836888)
    (Row.mk 40049 61440 80117 122880 37371590419 10000000000 38238082005197800167869289150)
    (Row.mk 80117 122880 3339 5120 37371590419 10000000000 1593407518663897022564413508) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C00
end
