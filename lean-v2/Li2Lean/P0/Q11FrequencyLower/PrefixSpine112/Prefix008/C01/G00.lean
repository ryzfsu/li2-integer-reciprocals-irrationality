/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 7443 5120 178651 122880 61866009799 10000000000 57090795028420526877410702982)
    (Row.mk 178651 122880 17867 12288 61866009799 10000000000 5709438803440549664299642622)
    (Row.mk 17867 12288 59563 40960 61866009799 10000000000 19032660343145212798202394466)
    (Row.mk 59563 40960 44677 30720 61864101829 10000000000 14275393503378255014991061641)
    (Row.mk 44677 30720 178727 122880 61864101829 10000000000 57105166986639709040040412036)
    (Row.mk 178727 122880 29791 20480 61864101829 10000000000 9518126658136295368204944386) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C01
end
