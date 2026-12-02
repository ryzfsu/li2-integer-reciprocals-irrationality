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

theorem lowerNat59 : ∀ j : Fin 64, (59 : Fin 64) < j → lRow59[j.val]! = 0 := by decide

theorem upperNat59 : ∀ j : Fin 64, j < (59 : Fin 64) → uRow59[j.val]! = 0 := by decide

theorem lDiagNat59 : lRow59[59]! = 1 := by decide

theorem uDiagNat59 : uRow59[59]! = 60 := by decide

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
