/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 9927 10240 119143 122880 6479309829 1250000000 45770500243826126142681838559)
    (Row.mk 119143 122880 59581 61440 6479309829 1250000000 22887070653692677716338447862)
    (Row.mk 59581 61440 39727 40960 6479309829 1250000000 15259260783228815707097510705)
    (Row.mk 39727 40960 745 768 25925632117 5000000000 286133896067090457820253942)
    (Row.mk 745 768 119219 122880 25925632117 5000000000 45785064370534504222231101721)
    (Row.mk 119219 122880 19873 20480 25925632117 5000000000 7631450891515268131941442390) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003D.C06
end
