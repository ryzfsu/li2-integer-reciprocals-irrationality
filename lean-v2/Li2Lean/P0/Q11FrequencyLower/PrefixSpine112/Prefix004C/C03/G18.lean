/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 21469 20480 128833 122880 3407379567 625000000 47624790541566213325168355571)
    (Row.mk 128833 122880 32213 30720 3407379567 625000000 11907105346871054918519682530)
    (Row.mk 32213 30720 42957 40960 3407379567 625000000 15877350738177186072182984588)
    (Row.mk 42957 40960 12889 12288 54532845539 10000000000 4763568302271254396141643302)
    (Row.mk 12889 12288 128909 122880 54532845539 10000000000 47639313812031490579634942357)
    (Row.mk 128909 122880 1343 1280 54532845539 10000000000 496280672734299066716682252) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C03
end
