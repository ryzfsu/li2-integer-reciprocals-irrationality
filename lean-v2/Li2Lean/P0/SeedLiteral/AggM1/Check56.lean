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

theorem lowerNat56 : ∀ j : Fin 64, (56 : Fin 64) < j → lRow56[j.val]! = 0 := by decide

theorem upperNat56 : ∀ j : Fin 64, j < (56 : Fin 64) → uRow56[j.val]! = 0 := by decide

theorem lDiagNat56 : lRow56[56]! = 1 := by decide

theorem uDiagNat56 : uRow56[56]! = 75 := by decide

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
