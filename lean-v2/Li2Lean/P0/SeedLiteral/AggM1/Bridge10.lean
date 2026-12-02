/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check10

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge10 (j : Fin 64) : lMat 10 j = (lRow10[j.val]! : F) := by rfl

theorem uRowBridge10 (j : Fin 64) : uMat 10 j = (uRow10[j.val]! : F) := by rfl

theorem lowerRow10 (j : Fin 64) (h : (10 : Fin 64) < j) : lMat 10 j = 0 := by
  rw [lRowBridge10, lowerNat10 j h]
  rfl

theorem upperRow10 (j : Fin 64) (h : j < (10 : Fin 64)) : uMat 10 j = 0 := by
  rw [uRowBridge10, upperNat10 j h]
  rfl

theorem lDiag10 : lMat 10 10 = 1 := by
  rw [lRowBridge10]
  change (lRow10[10]! : F) = 1
  rw [lDiagNat10]
  rfl

theorem uDiag10 : uMat 10 10 = d10 := by
  rw [uRowBridge10]
  change (uRow10[10]! : F) = d10
  rw [uDiagNat10]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
