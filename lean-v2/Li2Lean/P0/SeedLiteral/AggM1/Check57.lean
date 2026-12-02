/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.AggM1.GroupData07

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lowerNat57 : ∀ j : Fin 64, (57 : Fin 64) < j → lRow57[j.val]! = 0 := by decide

theorem upperNat57 : ∀ j : Fin 64, j < (57 : Fin 64) → uRow57[j.val]! = 0 := by decide

theorem lDiagNat57 : lRow57[57]! = 1 := by decide

theorem uDiagNat57 : uRow57[57]! = 74 := by decide

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
