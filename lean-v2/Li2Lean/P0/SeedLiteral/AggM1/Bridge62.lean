/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check62

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge62 (j : Fin 64) : lMat 62 j = (lRow62[j.val]! : F) := by rfl

theorem uRowBridge62 (j : Fin 64) : uMat 62 j = (uRow62[j.val]! : F) := by rfl

theorem lowerRow62 (j : Fin 64) (h : (62 : Fin 64) < j) : lMat 62 j = 0 := by
  rw [lRowBridge62, lowerNat62 j h]
  rfl

theorem upperRow62 (j : Fin 64) (h : j < (62 : Fin 64)) : uMat 62 j = 0 := by
  rw [uRowBridge62, upperNat62 j h]
  rfl

theorem lDiag62 : lMat 62 62 = 1 := by
  rw [lRowBridge62]
  change (lRow62[62]! : F) = 1
  rw [lDiagNat62]
  rfl

theorem uDiag62 : uMat 62 62 = d62 := by
  rw [uRowBridge62]
  change (uRow62[62]! : F) = d62
  rw [uDiagNat62]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
