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

theorem lowerNat10 : ∀ j : Fin 64, (10 : Fin 64) < j → lRow10[j.val]! = 0 := by decide

theorem upperNat10 : ∀ j : Fin 64, j < (10 : Fin 64) → uRow10[j.val]! = 0 := by decide

theorem lDiagNat10 : lRow10[10]! = 1 := by decide

theorem uDiagNat10 : uRow10[10]! = 42 := by decide

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
