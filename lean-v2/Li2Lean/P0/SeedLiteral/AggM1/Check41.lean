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

theorem lowerNat41 : ∀ j : Fin 64, (41 : Fin 64) < j → lRow41[j.val]! = 0 := by decide

theorem upperNat41 : ∀ j : Fin 64, j < (41 : Fin 64) → uRow41[j.val]! = 0 := by decide

theorem lDiagNat41 : lRow41[41]! = 1 := by decide

theorem uDiagNat41 : uRow41[41]! = 77 := by decide

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
