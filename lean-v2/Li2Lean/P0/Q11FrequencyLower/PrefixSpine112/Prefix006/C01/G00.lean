/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 6227 5120 149467 122880 59059205281 10000000000 51557618981949119570339345276)
    (Row.mk 149467 122880 74743 61440 59059205281 10000000000 25780615809614178669146889395)
    (Row.mk 74743 61440 9967 8192 59059205281 10000000000 3437656282775599934819734756)
    (Row.mk 9967 8192 37381 30720 14767345931 2500000000 12892114212292292631653697918)
    (Row.mk 37381 30720 149543 122880 14767345931 2500000000 51572069441836996866779082029)
    (Row.mk 149543 122880 24927 20480 14767345931 2500000000 8595947003273433694983070887) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C01
end
