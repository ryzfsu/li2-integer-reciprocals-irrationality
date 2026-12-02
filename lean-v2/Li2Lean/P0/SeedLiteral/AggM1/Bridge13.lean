/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check13

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge13 (j : Fin 64) : lMat 13 j = (lRow13[j.val]! : F) := by rfl

theorem uRowBridge13 (j : Fin 64) : uMat 13 j = (uRow13[j.val]! : F) := by rfl

theorem lowerRow13 (j : Fin 64) (h : (13 : Fin 64) < j) : lMat 13 j = 0 := by
  rw [lRowBridge13, lowerNat13 j h]
  rfl

theorem upperRow13 (j : Fin 64) (h : j < (13 : Fin 64)) : uMat 13 j = 0 := by
  rw [uRowBridge13, upperNat13 j h]
  rfl

theorem lDiag13 : lMat 13 13 = 1 := by
  rw [lRowBridge13]
  change (lRow13[13]! : F) = 1
  rw [lDiagNat13]
  rfl

theorem uDiag13 : uMat 13 13 = d13 := by
  rw [uRowBridge13]
  change (uRow13[13]! : F) = d13
  rw [uDiagNat13]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
