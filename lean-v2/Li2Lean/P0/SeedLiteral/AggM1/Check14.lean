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

theorem lowerNat14 : ∀ j : Fin 64, (14 : Fin 64) < j → lRow14[j.val]! = 0 := by decide

theorem upperNat14 : ∀ j : Fin 64, j < (14 : Fin 64) → uRow14[j.val]! = 0 := by decide

theorem lDiagNat14 : lRow14[14]! = 1 := by decide

theorem uDiagNat14 : uRow14[14]! = 22 := by decide

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
