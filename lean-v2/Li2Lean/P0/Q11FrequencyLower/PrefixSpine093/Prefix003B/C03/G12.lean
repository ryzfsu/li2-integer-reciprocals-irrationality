/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 1841 2048 110479 122880 49145124627 10000000000 44107876448346667287822007446)
    (Row.mk 110479 122880 55249 61440 49145124627 10000000000 22055763880767011561154635685)
    (Row.mk 55249 61440 36839 40960 49145124627 10000000000 14705059683655924589175628391)
    (Row.mk 36839 40960 13817 15360 49163720111 10000000000 5514853789581727099107327273)
    (Row.mk 13817 15360 22111 24576 49163720111 10000000000 8824496311719609555434419028)
    (Row.mk 22111 24576 18429 20480 49163720111 10000000000 7354355462801060051612343042) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C03
end
