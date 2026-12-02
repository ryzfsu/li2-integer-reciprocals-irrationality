/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 27207 20480 163261 122880 6107626631 1000000000 54176668124946173854155107929)
    (Row.mk 163261 122880 2041 1536 6107626631 1000000000 677253384170821727029044398)
    (Row.mk 2041 1536 54433 40960 6107626631 1000000000 18061291109855353763039249437)
    (Row.mk 54433 40960 81659 61440 30541270167 5000000000 27093737956324850027407375504)
    (Row.mk 81659 61440 163337 122880 30541270167 5000000000 54191078482919210590694481643)
    (Row.mk 163337 122880 13613 10240 30541270167 5000000000 4516223420031429028272898277) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C07
end
