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

theorem lowerNat47 : ∀ j : Fin 64, (47 : Fin 64) < j → lRow47[j.val]! = 0 := by decide

theorem upperNat47 : ∀ j : Fin 64, j < (47 : Fin 64) → uRow47[j.val]! = 0 := by decide

theorem lDiagNat47 : lRow47[47]! = 1 := by decide

theorem uDiagNat47 : uRow47[47]! = 70 := by decide

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
