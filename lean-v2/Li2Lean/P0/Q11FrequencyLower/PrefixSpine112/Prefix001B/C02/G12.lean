/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 1347 2048 80839 122880 9427159827 2500000000 38378597289342788723392268238)
    (Row.mk 80839 122880 40429 61440 9427159827 2500000000 19191147177070804430627837489)
    (Row.mk 40429 61440 26959 40960 9427159827 2500000000 12795330460961047575255663711)
    (Row.mk 26959 40960 79 120 1509377747 400000000 37489930054275202689099175)
    (Row.mk 79 120 16183 24576 1509377747 400000000 7678677066447203293524669102)
    (Row.mk 16183 24576 13489 20480 1509377747 400000000 6399513708811363079767206441) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C02
end
