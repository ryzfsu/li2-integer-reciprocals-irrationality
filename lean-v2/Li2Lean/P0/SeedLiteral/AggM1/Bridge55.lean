/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check55

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge55 (j : Fin 64) : lMat 55 j = (lRow55[j.val]! : F) := by rfl

theorem uRowBridge55 (j : Fin 64) : uMat 55 j = (uRow55[j.val]! : F) := by rfl

theorem lowerRow55 (j : Fin 64) (h : (55 : Fin 64) < j) : lMat 55 j = 0 := by
  rw [lRowBridge55, lowerNat55 j h]
  rfl

theorem upperRow55 (j : Fin 64) (h : j < (55 : Fin 64)) : uMat 55 j = 0 := by
  rw [uRowBridge55, upperNat55 j h]
  rfl

theorem lDiag55 : lMat 55 55 = 1 := by
  rw [lRowBridge55]
  change (lRow55[55]! : F) = 1
  rw [lDiagNat55]
  rfl

theorem uDiag55 : uMat 55 55 = d55 := by
  rw [uRowBridge55]
  change (uRow55[55]! : F) = d55
  rw [uDiagNat55]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
