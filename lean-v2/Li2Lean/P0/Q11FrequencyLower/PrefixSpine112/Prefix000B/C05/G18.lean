/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 2257 4096 67729 122880 15615091881 5000000000 35818411705434191473245257941)
    (Row.mk 67729 122880 16937 30720 15615091881 5000000000 8955534095265658032805199352)
    (Row.mk 16937 30720 22589 40960 15615091881 5000000000 11941953670779072171389765819)
    (Row.mk 22589 40960 33893 61440 15630637283 5000000000 17914792799635888456912013464)
    (Row.mk 33893 61440 13561 24576 15630637283 5000000000 7166662028376027941251914343)
    (Row.mk 13561 24576 1413 2560 15630637283 5000000000 746604888337002611565353870) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C05
end
