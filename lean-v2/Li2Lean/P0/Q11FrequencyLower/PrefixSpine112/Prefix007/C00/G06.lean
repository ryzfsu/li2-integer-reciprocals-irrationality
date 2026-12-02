/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 27283 20480 163717 122880 30562959451 5000000000 54263127201272844125584402562)
    (Row.mk 163717 122880 20467 15360 30562959451 5000000000 6783341187879363805068019024)
    (Row.mk 20467 15360 10917 8192 30562959451 5000000000 3618022119469260638151839634)
    (Row.mk 10917 8192 81887 61440 611320383 100000000 27136967034143690934903814243)
    (Row.mk 81887 61440 163793 122880 611320383 100000000 54277536331782866998774422310)
    (Row.mk 163793 122880 13651 10240 611320383 100000000 4523428215210658661805678203) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C00
end
