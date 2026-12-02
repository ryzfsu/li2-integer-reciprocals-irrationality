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

theorem lowerNat54 : ∀ j : Fin 64, (54 : Fin 64) < j → lRow54[j.val]! = 0 := by decide

theorem upperNat54 : ∀ j : Fin 64, j < (54 : Fin 64) → uRow54[j.val]! = 0 := by decide

theorem lDiagNat54 : lRow54[54]! = 1 := by decide

theorem uDiagNat54 : uRow54[54]! = 75 := by decide

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
