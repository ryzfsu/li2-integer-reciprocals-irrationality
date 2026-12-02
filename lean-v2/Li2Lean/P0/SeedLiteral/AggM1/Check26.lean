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

theorem lowerNat26 : ∀ j : Fin 64, (26 : Fin 64) < j → lRow26[j.val]! = 0 := by decide

theorem upperNat26 : ∀ j : Fin 64, j < (26 : Fin 64) → uRow26[j.val]! = 0 := by decide

theorem lDiagNat26 : lRow26[26]! = 1 := by decide

theorem uDiagNat26 : uRow26[26]! = 42 := by decide

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
