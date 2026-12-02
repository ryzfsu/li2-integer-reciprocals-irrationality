/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check49

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge49 (j : Fin 64) : lMat 49 j = (lRow49[j.val]! : F) := by rfl

theorem uRowBridge49 (j : Fin 64) : uMat 49 j = (uRow49[j.val]! : F) := by rfl

theorem lowerRow49 (j : Fin 64) (h : (49 : Fin 64) < j) : lMat 49 j = 0 := by
  rw [lRowBridge49, lowerNat49 j h]
  rfl

theorem upperRow49 (j : Fin 64) (h : j < (49 : Fin 64)) : uMat 49 j = 0 := by
  rw [uRowBridge49, upperNat49 j h]
  rfl

theorem lDiag49 : lMat 49 49 = 1 := by
  rw [lRowBridge49]
  change (lRow49[49]! : F) = 1
  rw [lDiagNat49]
  rfl

theorem uDiag49 : uMat 49 49 = d49 := by
  rw [uRowBridge49]
  change (uRow49[49]! : F) = d49
  rw [uDiagNat49]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
