/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 15351 20480 18425 24576 166036607 39062500 8113729088589236557820779651)
    (Row.mk 18425 24576 5759 7680 166036607 39062500 2535770174461080492898562319)
    (Row.mk 5759 7680 30721 40960 166036607 39062500 13525333369760181056136791013)
    (Row.mk 30721 40960 46091 61440 42528109587 10000000000 20289838698332123954164280597)
    (Row.mk 46091 61440 92201 122880 42528109587 10000000000 40583354653536698302376769499)
    (Row.mk 92201 122880 1537 2048 42528109587 10000000000 676450531331769791189618646) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C03
end
