/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.AggM1.GroupData04

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lowerNat34 : ∀ j : Fin 64, (34 : Fin 64) < j → lRow34[j.val]! = 0 := by decide

theorem upperNat34 : ∀ j : Fin 64, j < (34 : Fin 64) → uRow34[j.val]! = 0 := by decide

theorem lDiagNat34 : lRow34[34]! = 1 := by decide

theorem uDiagNat34 : uRow34[34]! = 22 := by decide

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
