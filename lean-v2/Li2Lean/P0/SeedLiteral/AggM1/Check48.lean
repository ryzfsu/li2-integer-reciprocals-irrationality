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

theorem lowerNat48 : ∀ j : Fin 64, (48 : Fin 64) < j → lRow48[j.val]! = 0 := by decide

theorem upperNat48 : ∀ j : Fin 64, j < (48 : Fin 64) → uRow48[j.val]! = 0 := by decide

theorem lDiagNat48 : lRow48[48]! = 1 := by decide

theorem uDiagNat48 : uRow48[48]! = 1 := by decide

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
