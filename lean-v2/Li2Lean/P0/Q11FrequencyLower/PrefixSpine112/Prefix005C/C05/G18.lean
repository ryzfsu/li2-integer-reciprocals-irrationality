/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 24053 20480 144337 122880 1815217017 312500000 50581652192037999106651002585)
    (Row.mk 144337 122880 36089 30720 1815217017 312500000 12646317240642915048928858588)
    (Row.mk 36089 30720 9625 8192 1815217017 312500000 3372592381156941431533532440)
    (Row.mk 9625 8192 72197 61440 29049172559 5000000000 25296251228194380500965565262)
    (Row.mk 72197 61440 144413 122880 29049172559 5000000000 50596119179678955865320718924)
    (Row.mk 144413 122880 3009 2560 29049172559 5000000000 1054161164317251711786603084) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C05
end
