/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 36821 20480 44189 24576 61653977267 10000000000 13013004749391492065417832232)
    (Row.mk 44189 24576 55241 30720 61653977267 10000000000 16267149167239435846500526941)
    (Row.mk 55241 30720 73661 40960 61653977267 10000000000 21690723194519116146337309251)
    (Row.mk 73661 40960 110501 61440 7707325519 1250000000 32537871245378747232620601926)
    (Row.mk 110501 61440 221021 122880 7707325519 1250000000 65079315390559400173596536130)
    (Row.mk 221021 122880 921 512 7707325519 1250000000 271178701179017850011850411) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C05
end
