/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.AggM1.GroupData01

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lowerNat08 : ∀ j : Fin 64, (8 : Fin 64) < j → lRow08[j.val]! = 0 := by decide

theorem upperNat08 : ∀ j : Fin 64, j < (8 : Fin 64) → uRow08[j.val]! = 0 := by decide

theorem lDiagNat08 : lRow08[8]! = 1 := by decide

theorem uDiagNat08 : uRow08[8]! = 62 := by decide

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
