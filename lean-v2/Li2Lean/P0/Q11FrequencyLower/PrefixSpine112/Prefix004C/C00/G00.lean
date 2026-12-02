/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 331 320 127123 122880 3379335783 625000000 47297936587746757160943054567)
    (Row.mk 127123 122880 63571 61440 3379335783 625000000 23650784574932195515358109646)
    (Row.mk 63571 61440 42387 40960 3379335783 625000000 15768400564239153584911527834)
    (Row.mk 42387 40960 6359 6144 27042250649 5000000000 2365441710815520197053317432)
    (Row.mk 6359 6144 127199 122880 27042250649 5000000000 47312466720647656811424344317)
    (Row.mk 127199 122880 21203 20480 27042250649 5000000000 7886016534288942366952707678) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C00
end
