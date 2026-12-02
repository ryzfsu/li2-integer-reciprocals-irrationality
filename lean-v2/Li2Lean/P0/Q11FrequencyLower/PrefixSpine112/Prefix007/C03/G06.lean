/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 27511 20480 33017 24576 15316830557 2500000000 10904492093865699619116291256)
    (Row.mk 33017 24576 10319 7680 15316830557 2500000000 3407878866185146278780469492)
    (Row.mk 10319 7680 55041 40960 15316830557 2500000000 18176554412006429275635497591)
    (Row.mk 55041 40960 82571 61440 15318240629 2500000000 27266632300250915964728639034)
    (Row.mk 82571 61440 165161 122880 15318240629 2500000000 54536865952412463835888967825)
    (Row.mk 165161 122880 2753 2048 15318240629 2500000000 909007788195894565788446604) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C03
end
