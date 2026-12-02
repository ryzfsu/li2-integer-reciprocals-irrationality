/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.AggM1.GroupData00

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lowerNat04 : ∀ j : Fin 64, (4 : Fin 64) < j → lRow04[j.val]! = 0 := by decide

theorem upperNat04 : ∀ j : Fin 64, j < (4 : Fin 64) → uRow04[j.val]! = 0 := by decide

theorem lDiagNat04 : lRow04[4]! = 1 := by decide

theorem uDiagNat04 : uRow04[4]! = 25 := by decide

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
