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

theorem lowerNat12 : ∀ j : Fin 64, (12 : Fin 64) < j → lRow12[j.val]! = 0 := by decide

theorem upperNat12 : ∀ j : Fin 64, j < (12 : Fin 64) → uRow12[j.val]! = 0 := by decide

theorem lDiagNat12 : lRow12[12]! = 1 := by decide

theorem uDiagNat12 : uRow12[12]! = 67 := by decide

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
