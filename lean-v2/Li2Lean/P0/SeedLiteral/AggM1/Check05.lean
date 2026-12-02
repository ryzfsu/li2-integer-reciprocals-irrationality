/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.AggM1.GroupData00

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lowerNat05 : ∀ j : Fin 64, (5 : Fin 64) < j → lRow05[j.val]! = 0 := by decide

theorem upperNat05 : ∀ j : Fin 64, j < (5 : Fin 64) → uRow05[j.val]! = 0 := by decide

theorem lDiagNat05 : lRow05[5]! = 1 := by decide

theorem uDiagNat05 : uRow05[5]! = 69 := by decide

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
