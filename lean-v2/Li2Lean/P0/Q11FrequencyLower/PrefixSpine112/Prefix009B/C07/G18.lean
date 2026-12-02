/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 6665 4096 199969 122880 60365279239 10000000000 61115711698896165544968538420)
    (Row.mk 199969 122880 49997 30720 60365279239 10000000000 15279823400155075323316547720)
    (Row.mk 49997 30720 66669 40960 60365279239 10000000000 20374291831138149839767659540)
    (Row.mk 66669 40960 100013 61440 2414682241 400000000 30563228688640090031670525904)
    (Row.mk 100013 61440 40009 24576 2414682241 400000000 12226007850443812478758790567)
    (Row.mk 40009 24576 521 320 2414682241 400000000 159202138328730900019108967) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C07
end
