/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 9433 10240 22643 24576 50024142231 10000000000 8926684764112710675239558492)
    (Row.mk 22643 24576 56617 61440 50024142231 10000000000 22318535886498774998281322595)
    (Row.mk 56617 61440 37751 40960 50024142231 10000000000 14880239900835702099489182832)
    (Row.mk 37751 40960 14159 15360 25021080731 5000000000 5580545951137230226107920035)
    (Row.mk 14159 15360 113291 122880 25021080731 5000000000 44648015492775374182857109820)
    (Row.mk 113291 122880 3777 4096 25021080731 5000000000 1488388778451510640150181620) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C01
end
