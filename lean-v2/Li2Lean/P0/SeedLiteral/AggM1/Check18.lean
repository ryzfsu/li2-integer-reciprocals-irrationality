/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.AggM1.GroupData02

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lowerNat18 : ∀ j : Fin 64, (18 : Fin 64) < j → lRow18[j.val]! = 0 := by decide

theorem upperNat18 : ∀ j : Fin 64, j < (18 : Fin 64) → uRow18[j.val]! = 0 := by decide

theorem lDiagNat18 : lRow18[18]! = 1 := by decide

theorem uDiagNat18 : uRow18[18]! = 49 := by decide

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
