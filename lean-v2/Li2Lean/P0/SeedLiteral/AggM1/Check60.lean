/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.AggM1.GroupData07

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lowerNat60 : ∀ j : Fin 64, (60 : Fin 64) < j → lRow60[j.val]! = 0 := by decide

theorem upperNat60 : ∀ j : Fin 64, j < (60 : Fin 64) → uRow60[j.val]! = 0 := by decide

theorem lDiagNat60 : lRow60[60]! = 1 := by decide

theorem uDiagNat60 : uRow60[60]! = 71 := by decide

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
