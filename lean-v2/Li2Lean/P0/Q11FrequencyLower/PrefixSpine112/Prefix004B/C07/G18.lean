/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 4233 4096 127009 122880 54039079407 10000000000 47276140810236426010079161244)
    (Row.mk 127009 122880 31757 30720 54039079407 10000000000 11819943372008678057277189883)
    (Row.mk 31757 30720 42349 40960 54039079407 10000000000 15761135382180593169888591443)
    (Row.mk 42349 40960 63533 61440 1351355797 250000000 23643519392881036894760066388)
    (Row.mk 63533 61440 25417 24576 1351355797 250000000 9458134281140007923355897413)
    (Row.mk 25417 24576 331 320 1351355797 250000000 123162250016562812891773520) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C07
end
