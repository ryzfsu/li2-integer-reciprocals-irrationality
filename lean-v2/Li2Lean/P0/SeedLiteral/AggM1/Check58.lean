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

theorem lowerNat58 : ∀ j : Fin 64, (58 : Fin 64) < j → lRow58[j.val]! = 0 := by decide

theorem upperNat58 : ∀ j : Fin 64, j < (58 : Fin 64) → uRow58[j.val]! = 0 := by decide

theorem lDiagNat58 : lRow58[58]! = 1 := by decide

theorem uDiagNat58 : uRow58[58]! = 79 := by decide

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
