/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 23673 20480 142057 122880 57620212719 10000000000 50147524367964081726531708462)
    (Row.mk 142057 122880 35519 30720 57620212719 10000000000 12537785763364821454481562961)
    (Row.mk 35519 30720 9473 8192 57620212719 10000000000 3343650781519379686590430232)
    (Row.mk 9473 8192 71057 61440 57632133753 10000000000 25079190187980904286710674717)
    (Row.mk 71057 61440 142133 122880 57632133753 10000000000 50161999012976123020608856502)
    (Row.mk 142133 122880 5923 5120 57632133753 10000000000 2090234068076547291444865207) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C00
end
