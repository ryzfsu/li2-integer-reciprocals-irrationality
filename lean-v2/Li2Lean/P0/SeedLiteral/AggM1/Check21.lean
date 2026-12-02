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

theorem lowerNat21 : ∀ j : Fin 64, (21 : Fin 64) < j → lRow21[j.val]! = 0 := by decide

theorem upperNat21 : ∀ j : Fin 64, j < (21 : Fin 64) → uRow21[j.val]! = 0 := by decide

theorem lDiagNat21 : lRow21[21]! = 1 := by decide

theorem uDiagNat21 : uRow21[21]! = 11 := by decide

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
