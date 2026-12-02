/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.AggM1.GroupData02

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lowerNat16 : ∀ j : Fin 64, (16 : Fin 64) < j → lRow16[j.val]! = 0 := by decide

theorem upperNat16 : ∀ j : Fin 64, j < (16 : Fin 64) → uRow16[j.val]! = 0 := by decide

theorem lDiagNat16 : lRow16[16]! = 1 := by decide

theorem uDiagNat16 : uRow16[16]! = 58 := by decide

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
