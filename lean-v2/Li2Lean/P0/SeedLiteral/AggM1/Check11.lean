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

theorem lowerNat11 : ∀ j : Fin 64, (11 : Fin 64) < j → lRow11[j.val]! = 0 := by decide

theorem upperNat11 : ∀ j : Fin 64, j < (11 : Fin 64) → uRow11[j.val]! = 0 := by decide

theorem lDiagNat11 : lRow11[11]! = 1 := by decide

theorem uDiagNat11 : uRow11[11]! = 1 := by decide

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
