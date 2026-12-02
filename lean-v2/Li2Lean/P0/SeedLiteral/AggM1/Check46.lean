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

theorem lowerNat46 : ∀ j : Fin 64, (46 : Fin 64) < j → lRow46[j.val]! = 0 := by decide

theorem upperNat46 : ∀ j : Fin 64, j < (46 : Fin 64) → uRow46[j.val]! = 0 := by decide

theorem lDiagNat46 : lRow46[46]! = 1 := by decide

theorem uDiagNat46 : uRow46[46]! = 2 := by decide

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
