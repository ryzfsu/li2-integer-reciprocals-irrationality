/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check02

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge02 (j : Fin 64) : lMat 2 j = (lRow02[j.val]! : F) := by rfl

theorem uRowBridge02 (j : Fin 64) : uMat 2 j = (uRow02[j.val]! : F) := by rfl

theorem lowerRow02 (j : Fin 64) (h : (2 : Fin 64) < j) : lMat 2 j = 0 := by
  rw [lRowBridge02, lowerNat02 j h]
  rfl

theorem upperRow02 (j : Fin 64) (h : j < (2 : Fin 64)) : uMat 2 j = 0 := by
  rw [uRowBridge02, upperNat02 j h]
  rfl

theorem lDiag02 : lMat 2 2 = 1 := by
  rw [lRowBridge02]
  change (lRow02[2]! : F) = 1
  rw [lDiagNat02]
  rfl

theorem uDiag02 : uMat 2 2 = d02 := by
  rw [uRowBridge02]
  change (uRow02[2]! : F) = d02
  rw [uDiagNat02]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
