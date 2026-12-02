/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 759 1024 91099 122880 8418729211 2000000000 40370023062531571911877673140)
    (Row.mk 91099 122880 45559 61440 8418729211 2000000000 20186851035938428918136350865)
    (Row.mk 45559 61440 30379 40960 8418729211 2000000000 13459127016747174442727222372)
    (Row.mk 30379 40960 22789 30720 42116640363 10000000000 10095264999408508999583397072)
    (Row.mk 22789 30720 18235 24576 42116640363 10000000000 8076947782812572060134561427)
    (Row.mk 18235 24576 15199 20480 42116640363 10000000000 6731402966589409588976939055) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C01
end
