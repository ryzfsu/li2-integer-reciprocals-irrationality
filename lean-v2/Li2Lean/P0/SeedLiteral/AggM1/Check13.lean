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

theorem lowerNat13 : ∀ j : Fin 64, (13 : Fin 64) < j → lRow13[j.val]! = 0 := by decide

theorem upperNat13 : ∀ j : Fin 64, j < (13 : Fin 64) → uRow13[j.val]! = 0 := by decide

theorem lDiagNat13 : lRow13[13]! = 1 := by decide

theorem uDiagNat13 : uRow13[13]! = 14 := by decide

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
