/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check25

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge25 (j : Fin 64) : lMat 25 j = (lRow25[j.val]! : F) := by rfl

theorem uRowBridge25 (j : Fin 64) : uMat 25 j = (uRow25[j.val]! : F) := by rfl

theorem lowerRow25 (j : Fin 64) (h : (25 : Fin 64) < j) : lMat 25 j = 0 := by
  rw [lRowBridge25, lowerNat25 j h]
  rfl

theorem upperRow25 (j : Fin 64) (h : j < (25 : Fin 64)) : uMat 25 j = 0 := by
  rw [uRowBridge25, upperNat25 j h]
  rfl

theorem lDiag25 : lMat 25 25 = 1 := by
  rw [lRowBridge25]
  change (lRow25[25]! : F) = 1
  rw [lDiagNat25]
  rfl

theorem uDiag25 : uMat 25 25 = d25 := by
  rw [uRowBridge25]
  change (uRow25[25]! : F) = d25
  rw [uDiagNat25]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
