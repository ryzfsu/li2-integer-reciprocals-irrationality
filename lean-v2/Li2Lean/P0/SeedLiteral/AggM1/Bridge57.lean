/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check57

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge57 (j : Fin 64) : lMat 57 j = (lRow57[j.val]! : F) := by rfl

theorem uRowBridge57 (j : Fin 64) : uMat 57 j = (uRow57[j.val]! : F) := by rfl

theorem lowerRow57 (j : Fin 64) (h : (57 : Fin 64) < j) : lMat 57 j = 0 := by
  rw [lRowBridge57, lowerNat57 j h]
  rfl

theorem upperRow57 (j : Fin 64) (h : j < (57 : Fin 64)) : uMat 57 j = 0 := by
  rw [uRowBridge57, upperNat57 j h]
  rfl

theorem lDiag57 : lMat 57 57 = 1 := by
  rw [lRowBridge57]
  change (lRow57[57]! : F) = 1
  rw [lDiagNat57]
  rfl

theorem uDiag57 : uMat 57 57 = d57 := by
  rw [uRowBridge57]
  change (uRow57[57]! : F) = d57
  rw [uDiagNat57]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
