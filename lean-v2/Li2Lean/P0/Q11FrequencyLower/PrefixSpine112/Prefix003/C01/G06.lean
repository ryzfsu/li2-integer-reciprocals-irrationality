/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 17631 20480 21161 24576 23789460727 5000000000 8641783323244356609247630473)
    (Row.mk 21161 24576 3307 3840 23789460727 5000000000 1350392936159579875674074963)
    (Row.mk 3307 3840 35281 40960 23789460727 5000000000 14405410424241409171407655064)
    (Row.mk 35281 40960 52931 61440 47598517863 10000000000 21609944281540605957949357400)
    (Row.mk 52931 61440 105881 122880 47598517863 10000000000 43223545828183921403031011653)
    (Row.mk 105881 122880 1765 2048 47598517863 10000000000 720453384467312765629305241) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C01
end
