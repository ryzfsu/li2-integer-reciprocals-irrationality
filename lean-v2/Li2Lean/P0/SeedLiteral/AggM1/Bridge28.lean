/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check28

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge28 (j : Fin 64) : lMat 28 j = (lRow28[j.val]! : F) := by rfl

theorem uRowBridge28 (j : Fin 64) : uMat 28 j = (uRow28[j.val]! : F) := by rfl

theorem lowerRow28 (j : Fin 64) (h : (28 : Fin 64) < j) : lMat 28 j = 0 := by
  rw [lRowBridge28, lowerNat28 j h]
  rfl

theorem upperRow28 (j : Fin 64) (h : j < (28 : Fin 64)) : uMat 28 j = 0 := by
  rw [uRowBridge28, upperNat28 j h]
  rfl

theorem lDiag28 : lMat 28 28 = 1 := by
  rw [lRowBridge28]
  change (lRow28[28]! : F) = 1
  rw [lDiagNat28]
  rfl

theorem uDiag28 : uMat 28 28 = d28 := by
  rw [uRowBridge28]
  change (uRow28[28]! : F) = d28
  rw [uDiagNat28]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
