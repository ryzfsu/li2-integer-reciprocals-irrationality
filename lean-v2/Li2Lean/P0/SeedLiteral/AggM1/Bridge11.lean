/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check11

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge11 (j : Fin 64) : lMat 11 j = (lRow11[j.val]! : F) := by rfl

theorem uRowBridge11 (j : Fin 64) : uMat 11 j = (uRow11[j.val]! : F) := by rfl

theorem lowerRow11 (j : Fin 64) (h : (11 : Fin 64) < j) : lMat 11 j = 0 := by
  rw [lRowBridge11, lowerNat11 j h]
  rfl

theorem upperRow11 (j : Fin 64) (h : j < (11 : Fin 64)) : uMat 11 j = 0 := by
  rw [uRowBridge11, upperNat11 j h]
  rfl

theorem lDiag11 : lMat 11 11 = 1 := by
  rw [lRowBridge11]
  change (lRow11[11]! : F) = 1
  rw [lDiagNat11]
  rfl

theorem uDiag11 : uMat 11 11 = d11 := by
  rw [uRowBridge11]
  change (uRow11[11]! : F) = d11
  rw [uDiagNat11]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
