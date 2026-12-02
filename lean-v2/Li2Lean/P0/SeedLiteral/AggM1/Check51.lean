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

theorem lowerNat51 : ∀ j : Fin 64, (51 : Fin 64) < j → lRow51[j.val]! = 0 := by decide

theorem upperNat51 : ∀ j : Fin 64, j < (51 : Fin 64) → uRow51[j.val]! = 0 := by decide

theorem lDiagNat51 : lRow51[51]! = 1 := by decide

theorem uDiagNat51 : uRow51[51]! = 1 := by decide

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
