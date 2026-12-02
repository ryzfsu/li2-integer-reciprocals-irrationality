/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 12549 10240 150607 122880 14815022627 2500000000 51774350998975122676801483064)
    (Row.mk 150607 122880 75313 61440 14815022627 2500000000 25888981374670594350258331737)
    (Row.mk 75313 61440 10043 8192 14815022627 2500000000 3452104965667976714573054445)
    (Row.mk 10043 8192 18833 15360 59269985603 10000000000 6473148275751697734128775139)
    (Row.mk 18833 15360 150683 122880 59269985603 10000000000 51788797912326054436041468451)
    (Row.mk 150683 122880 25117 20480 59269985603 10000000000 8632068267326689968398939742) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C03
end
