/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.AggM1.GroupData04

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lowerNat39 : ∀ j : Fin 64, (39 : Fin 64) < j → lRow39[j.val]! = 0 := by decide

theorem upperNat39 : ∀ j : Fin 64, j < (39 : Fin 64) → uRow39[j.val]! = 0 := by decide

theorem lDiagNat39 : lRow39[39]! = 1 := by decide

theorem uDiagNat39 : uRow39[39]! = 65 := by decide

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
