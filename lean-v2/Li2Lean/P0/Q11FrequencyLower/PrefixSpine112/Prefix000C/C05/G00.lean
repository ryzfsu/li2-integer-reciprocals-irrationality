/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 2959 5120 14207 24576 32982054817 10000000000 7293169883374881471782596032)
    (Row.mk 14207 24576 35527 61440 32982054817 10000000000 18234783289066973549082157312)
    (Row.mk 35527 61440 23691 40960 32982054817 10000000000 12157761232453378183664275535)
    (Row.mk 23691 40960 17773 30720 16505712559 5000000000 9119250193641454925825640214)
    (Row.mk 17773 30720 71111 122880 16505712559 5000000000 36480717809763847158542980388)
    (Row.mk 71111 122880 2371 4096 16505712559 5000000000 1216147826765568538019957802) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C05
end
