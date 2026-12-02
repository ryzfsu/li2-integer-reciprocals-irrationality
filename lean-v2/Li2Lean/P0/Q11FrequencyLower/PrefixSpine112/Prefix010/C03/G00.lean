/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 8697 5120 208747 122880 15194503133 2500000000 62769624287311915595826011777)
    (Row.mk 208747 122880 104383 61440 15194503133 2500000000 31386601112342803141372987913)
    (Row.mk 104383 61440 13919 8192 15194503133 2500000000 4185118676921114707183632538)
    (Row.mk 13919 8192 52201 30720 6078143849 1000000000 15695089518676666958568336989)
    (Row.mk 52201 30720 208823 122880 6078143849 1000000000 62783935987356856901235207100)
    (Row.mk 208823 122880 34807 20480 6078143849 1000000000 10464585648628116070529645497) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C03
end
