/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check47

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge47 (j : Fin 64) : lMat 47 j = (lRow47[j.val]! : F) := by rfl

theorem uRowBridge47 (j : Fin 64) : uMat 47 j = (uRow47[j.val]! : F) := by rfl

theorem lowerRow47 (j : Fin 64) (h : (47 : Fin 64) < j) : lMat 47 j = 0 := by
  rw [lRowBridge47, lowerNat47 j h]
  rfl

theorem upperRow47 (j : Fin 64) (h : j < (47 : Fin 64)) : uMat 47 j = 0 := by
  rw [uRowBridge47, upperNat47 j h]
  rfl

theorem lDiag47 : lMat 47 47 = 1 := by
  rw [lRowBridge47]
  change (lRow47[47]! : F) = 1
  rw [lDiagNat47]
  rfl

theorem uDiag47 : uMat 47 47 = d47 := by
  rw [uRowBridge47]
  change (uRow47[47]! : F) = d47
  rw [uDiagNat47]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
