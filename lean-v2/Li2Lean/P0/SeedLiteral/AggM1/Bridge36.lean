/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check36

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge36 (j : Fin 64) : lMat 36 j = (lRow36[j.val]! : F) := by rfl

theorem uRowBridge36 (j : Fin 64) : uMat 36 j = (uRow36[j.val]! : F) := by rfl

theorem lowerRow36 (j : Fin 64) (h : (36 : Fin 64) < j) : lMat 36 j = 0 := by
  rw [lRowBridge36, lowerNat36 j h]
  rfl

theorem upperRow36 (j : Fin 64) (h : j < (36 : Fin 64)) : uMat 36 j = 0 := by
  rw [uRowBridge36, upperNat36 j h]
  rfl

theorem lDiag36 : lMat 36 36 = 1 := by
  rw [lRowBridge36]
  change (lRow36[36]! : F) = 1
  rw [lDiagNat36]
  rfl

theorem uDiag36 : uMat 36 36 = d36 := by
  rw [uRowBridge36]
  change (uRow36[36]! : F) = d36
  rw [uDiagNat36]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
