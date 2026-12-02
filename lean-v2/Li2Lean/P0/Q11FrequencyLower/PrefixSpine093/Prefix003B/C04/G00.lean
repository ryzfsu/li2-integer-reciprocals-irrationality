/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1153 1280 110707 122880 49219434153 10000000000 44151690640153475445763299323)
    (Row.mk 110707 122880 55363 61440 49219434153 10000000000 22077670834343185548895743534)
    (Row.mk 55363 61440 7383 8192 49219434153 10000000000 2943932844902420080468371727)
    (Row.mk 7383 8192 27691 30720 49237981373 10000000000 11040660913677284878251090462)
    (Row.mk 27691 30720 110783 122880 49237981373 10000000000 44166294612210757774984100605)
    (Row.mk 110783 122880 18467 20480 49237981373 10000000000 7361657591007837628798067643) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C04
end
