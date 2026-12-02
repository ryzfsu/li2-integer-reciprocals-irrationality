/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 10411 20480 12497 24576 2816391203 1000000000 6957731051142223998443861455)
    (Row.mk 12497 24576 7813 15360 2816391203 1000000000 4349049090443149551964338456)
    (Row.mk 7813 15360 20841 40960 2816391203 1000000000 11598710047656503756801524955)
    (Row.mk 20841 40960 31271 61440 28200839101 10000000000 17399933756999830910559116361)
    (Row.mk 31271 61440 62561 122880 28200839101 10000000000 34803604836651238431142497858)
    (Row.mk 62561 122880 1043 2048 28200839101 10000000000 580122368515663742769060055) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C02
end
