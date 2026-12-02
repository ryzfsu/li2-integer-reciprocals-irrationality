/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 7349 4096 220489 122880 61617103467 10000000000 64979271395573169695140099976)
    (Row.mk 220489 122880 55127 30720 61617103467 10000000000 16245711123889030630649410562)
    (Row.mk 55127 30720 73509 40960 61617103467 10000000000 21662139196036353527839268433)
    (Row.mk 73509 40960 110273 61440 61621698841 10000000000 32494995336616604682470231753)
    (Row.mk 110273 61440 44113 24576 61621698841 10000000000 12998712750185958816373689371)
    (Row.mk 44113 24576 9191 5120 61621698841 10000000000 2708214034216668319889321440) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C04
end
