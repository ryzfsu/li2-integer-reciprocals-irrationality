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

theorem lowerNat62 : ∀ j : Fin 64, (62 : Fin 64) < j → lRow62[j.val]! = 0 := by decide

theorem upperNat62 : ∀ j : Fin 64, j < (62 : Fin 64) → uRow62[j.val]! = 0 := by decide

theorem lDiagNat62 : lRow62[62]! = 1 := by decide

theorem uDiagNat62 : uRow62[62]! = 40 := by decide

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
