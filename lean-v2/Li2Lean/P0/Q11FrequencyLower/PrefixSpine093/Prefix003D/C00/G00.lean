/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 121 128 116179 122880 25472672063 5000000000 45202230687504467935122572826)
    (Row.mk 116179 122880 58099 61440 25472672063 5000000000 22602937565261347925476854910)
    (Row.mk 58099 61440 38739 40960 25472672063 5000000000 15069839850490327309625232184)
    (Row.mk 38739 40960 29059 30720 50962744637 10000000000 11303290987588665758045590992)
    (Row.mk 29059 30720 23251 24576 50962744637 10000000000 9043361665435814854258519471)
    (Row.mk 23251 24576 19379 20480 50962744637 10000000000 7536742113658258167413783664) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C00
end
