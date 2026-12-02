/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 14753 10240 35411 24576 30948930917 5000000000 11357788640827232266767658622)
    (Row.mk 35411 24576 88537 61440 30948930917 5000000000 28396268568881736975620985104)
    (Row.mk 88537 61440 59031 40960 30948930917 5000000000 18932043686753451540539834270)
    (Row.mk 59031 40960 22139 15360 61897389199 10000000000 7099965621453614516515726817)
    (Row.mk 22139 15360 177131 122880 61897389199 10000000000 56803318871871270728675542317)
    (Row.mk 177131 122880 5905 4096 61897389199 10000000000 1893563758699651003870612756) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C05
end
