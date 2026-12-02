/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.AggM1.GroupData03

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lowerNat24 : ∀ j : Fin 64, (24 : Fin 64) < j → lRow24[j.val]! = 0 := by decide

theorem upperNat24 : ∀ j : Fin 64, j < (24 : Fin 64) → uRow24[j.val]! = 0 := by decide

theorem lDiagNat24 : lRow24[24]! = 1 := by decide

theorem uDiagNat24 : uRow24[24]! = 18 := by decide

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
