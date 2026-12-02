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

theorem lowerNat15 : ∀ j : Fin 64, (15 : Fin 64) < j → lRow15[j.val]! = 0 := by decide

theorem upperNat15 : ∀ j : Fin 64, j < (15 : Fin 64) → uRow15[j.val]! = 0 := by decide

theorem lDiagNat15 : lRow15[15]! = 1 := by decide

theorem uDiagNat15 : uRow15[15]! = 82 := by decide

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
