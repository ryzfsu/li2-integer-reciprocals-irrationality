/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 21621 20480 25949 24576 27376501391 5000000000 9559809986778039787418793641)
    (Row.mk 25949 24576 32441 30720 27376501391 5000000000 11950669969715110649477791214)
    (Row.mk 32441 30720 43261 40960 27376501391 5000000000 15935436601721879602530395204)
    (Row.mk 43261 40960 64901 61440 13691896133 2500000000 23904969856405019473262535436)
    (Row.mk 64901 61440 129821 122880 13691896133 2500000000 47813569601797893082227456653)
    (Row.mk 129821 122880 541 512 13691896133 2500000000 199238331133889374874381146) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C05
end
