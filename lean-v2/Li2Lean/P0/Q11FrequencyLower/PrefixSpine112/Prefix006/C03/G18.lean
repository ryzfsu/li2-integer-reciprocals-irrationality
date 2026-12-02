/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 25117 20480 150721 122880 29639933199 5000000000 51796021280918908529704937744)
    (Row.mk 150721 122880 7537 6144 29639933199 5000000000 2589981647160271512937975129)
    (Row.mk 7537 6144 50253 40960 29639933199 5000000000 17267748196940924597939648597)
    (Row.mk 50253 40960 75389 61440 59289732879 10000000000 25903428111887003531466893900)
    (Row.mk 75389 61440 150797 122880 59289732879 10000000000 51810467842062197126254751967)
    (Row.mk 150797 122880 1571 1280 59289732879 10000000000 539729994225941772670249210) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C03
end
