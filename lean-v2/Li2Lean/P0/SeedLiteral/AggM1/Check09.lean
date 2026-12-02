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

theorem lowerNat09 : ∀ j : Fin 64, (9 : Fin 64) < j → lRow09[j.val]! = 0 := by decide

theorem upperNat09 : ∀ j : Fin 64, j < (9 : Fin 64) → uRow09[j.val]! = 0 := by decide

theorem lDiagNat09 : lRow09[9]! = 1 := by decide

theorem uDiagNat09 : uRow09[9]! = 82 := by decide

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
