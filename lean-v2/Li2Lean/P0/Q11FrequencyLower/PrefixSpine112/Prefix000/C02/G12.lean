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

theorem g12 : chainSix packedCoefficients
    (Row.mk 1043 2048 62599 122880 5647521333 2000000000 34811079336880996798086382229)
    (Row.mk 62599 122880 31309 61440 5647521333 2000000000 17407408257245162404575356875)
    (Row.mk 31309 61440 20879 40960 5647521333 2000000000 11606184547927790465215077902)
    (Row.mk 20879 40960 979 1920 28274222673 10000000000 544098292574620194873723625)
    (Row.mk 979 1920 12535 24576 28274222673 10000000000 6965205551496567414853259915)
    (Row.mk 12535 24576 10449 20480 28274222673 10000000000 5804960790320057894139840982) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C02
end
