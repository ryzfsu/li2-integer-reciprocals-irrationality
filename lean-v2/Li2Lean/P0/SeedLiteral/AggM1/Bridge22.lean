/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check22

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge22 (j : Fin 64) : lMat 22 j = (lRow22[j.val]! : F) := by rfl

theorem uRowBridge22 (j : Fin 64) : uMat 22 j = (uRow22[j.val]! : F) := by rfl

theorem lowerRow22 (j : Fin 64) (h : (22 : Fin 64) < j) : lMat 22 j = 0 := by
  rw [lRowBridge22, lowerNat22 j h]
  rfl

theorem upperRow22 (j : Fin 64) (h : j < (22 : Fin 64)) : uMat 22 j = 0 := by
  rw [uRowBridge22, upperNat22 j h]
  rfl

theorem lDiag22 : lMat 22 22 = 1 := by
  rw [lRowBridge22]
  change (lRow22[22]! : F) = 1
  rw [lDiagNat22]
  rfl

theorem uDiag22 : uMat 22 22 = d22 := by
  rw [uRowBridge22]
  change (uRow22[22]! : F) = d22
  rw [uDiagNat22]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
