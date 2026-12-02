/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check53

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge53 (j : Fin 64) : lMat 53 j = (lRow53[j.val]! : F) := by rfl

theorem uRowBridge53 (j : Fin 64) : uMat 53 j = (uRow53[j.val]! : F) := by rfl

theorem lowerRow53 (j : Fin 64) (h : (53 : Fin 64) < j) : lMat 53 j = 0 := by
  rw [lRowBridge53, lowerNat53 j h]
  rfl

theorem upperRow53 (j : Fin 64) (h : j < (53 : Fin 64)) : uMat 53 j = 0 := by
  rw [uRowBridge53, upperNat53 j h]
  rfl

theorem lDiag53 : lMat 53 53 = 1 := by
  rw [lRowBridge53]
  change (lRow53[53]! : F) = 1
  rw [lDiagNat53]
  rfl

theorem uDiag53 : uMat 53 53 = d53 := by
  rw [uRowBridge53]
  change (uRow53[53]! : F) = d53
  rw [uDiagNat53]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
