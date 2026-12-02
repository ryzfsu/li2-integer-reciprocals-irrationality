/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 369 320 28343 24576 11509683337 2000000000 10016477052209440735718843874)
    (Row.mk 28343 24576 70867 61440 11509683337 2000000000 25043002119045054385372565901)
    (Row.mk 70867 61440 47251 40960 11509683337 2000000000 16696541066302024083094176465)
    (Row.mk 47251 40960 35443 30720 2878020739 500000000 12523310535874652758913071339)
    (Row.mk 35443 30720 141791 122880 2878020739 500000000 50096861071871241019301721660)
    (Row.mk 141791 122880 4727 4096 2878020739 500000000 1670015999467582568602123947) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C00
end
