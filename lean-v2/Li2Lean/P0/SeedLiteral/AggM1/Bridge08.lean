/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check08

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge08 (j : Fin 64) : lMat 8 j = (lRow08[j.val]! : F) := by rfl

theorem uRowBridge08 (j : Fin 64) : uMat 8 j = (uRow08[j.val]! : F) := by rfl

theorem lowerRow08 (j : Fin 64) (h : (8 : Fin 64) < j) : lMat 8 j = 0 := by
  rw [lRowBridge08, lowerNat08 j h]
  rfl

theorem upperRow08 (j : Fin 64) (h : j < (8 : Fin 64)) : uMat 8 j = 0 := by
  rw [uRowBridge08, upperNat08 j h]
  rfl

theorem lDiag08 : lMat 8 8 = 1 := by
  rw [lRowBridge08]
  change (lRow08[8]! : F) = 1
  rw [lDiagNat08]
  rfl

theorem uDiag08 : uMat 8 8 = d08 := by
  rw [uRowBridge08]
  change (uRow08[8]! : F) = d08
  rw [uDiagNat08]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
