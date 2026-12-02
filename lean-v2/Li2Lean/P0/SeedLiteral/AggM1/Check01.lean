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

theorem lowerNat01 : ∀ j : Fin 64, (1 : Fin 64) < j → lRow01[j.val]! = 0 := by decide

theorem upperNat01 : ∀ j : Fin 64, j < (1 : Fin 64) → uRow01[j.val]! = 0 := by decide

theorem lDiagNat01 : lRow01[1]! = 1 := by decide

theorem uDiagNat01 : uRow01[1]! = 4 := by decide

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
