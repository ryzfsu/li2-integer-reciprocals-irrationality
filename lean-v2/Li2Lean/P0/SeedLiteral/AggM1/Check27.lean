/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.AggM1.GroupData03

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lowerNat27 : ∀ j : Fin 64, (27 : Fin 64) < j → lRow27[j.val]! = 0 := by decide

theorem upperNat27 : ∀ j : Fin 64, j < (27 : Fin 64) → uRow27[j.val]! = 0 := by decide

theorem lDiagNat27 : lRow27[27]! = 1 := by decide

theorem uDiagNat27 : uRow27[27]! = 46 := by decide

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
