/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.AggM1.GroupData06

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lowerNat49 : ∀ j : Fin 64, (49 : Fin 64) < j → lRow49[j.val]! = 0 := by decide

theorem upperNat49 : ∀ j : Fin 64, j < (49 : Fin 64) → uRow49[j.val]! = 0 := by decide

theorem lDiagNat49 : lRow49[49]! = 1 := by decide

theorem uDiagNat49 : uRow49[49]! = 72 := by decide

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
