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

theorem lowerNat00 : ∀ j : Fin 64, (0 : Fin 64) < j → lRow00[j.val]! = 0 := by decide

theorem upperNat00 : ∀ j : Fin 64, j < (0 : Fin 64) → uRow00[j.val]! = 0 := by decide

theorem lDiagNat00 : lRow00[0]! = 1 := by decide

theorem uDiagNat00 : uRow00[0]! = 45 := by decide

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
