/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.AggM1.GroupData05

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lowerNat40 : ∀ j : Fin 64, (40 : Fin 64) < j → lRow40[j.val]! = 0 := by decide

theorem upperNat40 : ∀ j : Fin 64, j < (40 : Fin 64) → uRow40[j.val]! = 0 := by decide

theorem lDiagNat40 : lRow40[40]! = 1 := by decide

theorem uDiagNat40 : uRow40[40]! = 18 := by decide

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
