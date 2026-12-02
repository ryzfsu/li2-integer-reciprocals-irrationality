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

theorem lowerNat43 : ∀ j : Fin 64, (43 : Fin 64) < j → lRow43[j.val]! = 0 := by decide

theorem upperNat43 : ∀ j : Fin 64, j < (43 : Fin 64) → uRow43[j.val]! = 0 := by decide

theorem lDiagNat43 : lRow43[43]! = 1 := by decide

theorem uDiagNat43 : uRow43[43]! = 28 := by decide

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
