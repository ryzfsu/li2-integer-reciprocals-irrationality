/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.AggM1.GroupData00

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lowerNat02 : ∀ j : Fin 64, (2 : Fin 64) < j → lRow02[j.val]! = 0 := by decide

theorem upperNat02 : ∀ j : Fin 64, j < (2 : Fin 64) → uRow02[j.val]! = 0 := by decide

theorem lDiagNat02 : lRow02[2]! = 1 := by decide

theorem uDiagNat02 : uRow02[2]! = 12 := by decide

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
