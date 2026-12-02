/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.AggM1.GroupData05

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lowerNat42 : ∀ j : Fin 64, (42 : Fin 64) < j → lRow42[j.val]! = 0 := by decide

theorem upperNat42 : ∀ j : Fin 64, j < (42 : Fin 64) → uRow42[j.val]! = 0 := by decide

theorem lDiagNat42 : lRow42[42]! = 1 := by decide

theorem uDiagNat42 : uRow42[42]! = 77 := by decide

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
