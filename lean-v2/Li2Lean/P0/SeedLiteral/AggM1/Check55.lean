/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.AggM1.GroupData06

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lowerNat55 : ∀ j : Fin 64, (55 : Fin 64) < j → lRow55[j.val]! = 0 := by decide

theorem upperNat55 : ∀ j : Fin 64, j < (55 : Fin 64) → uRow55[j.val]! = 0 := by decide

theorem lDiagNat55 : lRow55[55]! = 1 := by decide

theorem uDiagNat55 : uRow55[55]! = 35 := by decide

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
