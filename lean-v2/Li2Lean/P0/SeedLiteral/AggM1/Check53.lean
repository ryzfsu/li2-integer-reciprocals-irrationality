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

theorem lowerNat53 : ∀ j : Fin 64, (53 : Fin 64) < j → lRow53[j.val]! = 0 := by decide

theorem upperNat53 : ∀ j : Fin 64, j < (53 : Fin 64) → uRow53[j.val]! = 0 := by decide

theorem lDiagNat53 : lRow53[53]! = 1 := by decide

theorem uDiagNat53 : uRow53[53]! = 64 := by decide

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
