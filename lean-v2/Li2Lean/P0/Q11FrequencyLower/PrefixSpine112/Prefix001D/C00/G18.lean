/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 14553 20480 87337 122880 40543884567 10000000000 39640957529172176519723941335)
    (Row.mk 87337 122880 21839 30720 40543884567 10000000000 9911160710937097407035399537)
    (Row.mk 21839 30720 5825 8192 40543884567 10000000000 2643221875040211371353223703)
    (Row.mk 5825 8192 43697 61440 40567847583 10000000000 19826006687372821397331074025)
    (Row.mk 43697 61440 87413 122880 40567847583 10000000000 39655698591184926277322163352)
    (Row.mk 87413 122880 3643 5120 40567847583 10000000000 1652474323955422396819890287) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C00
end
