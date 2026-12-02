/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 6773 10240 16259 24576 37914589459 10000000000 7693463382748864192559891662)
    (Row.mk 16259 24576 40657 61440 37914589459 10000000000 19235506558017561627995108219)
    (Row.mk 40657 61440 27111 40960 37914589459 10000000000 12824903094172507232667084953)
    (Row.mk 27111 40960 10169 15360 1897012781 500000000 4809800676650229420202843939)
    (Row.mk 10169 15360 81371 122880 1897012781 500000000 38482101508098379255214728554)
    (Row.mk 81371 122880 2713 4096 1897012781 500000000 1282859918907248810825156679) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C03
end
