/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check19

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge19 (j : Fin 64) : lMat 19 j = (lRow19[j.val]! : F) := by rfl

theorem uRowBridge19 (j : Fin 64) : uMat 19 j = (uRow19[j.val]! : F) := by rfl

theorem lowerRow19 (j : Fin 64) (h : (19 : Fin 64) < j) : lMat 19 j = 0 := by
  rw [lRowBridge19, lowerNat19 j h]
  rfl

theorem upperRow19 (j : Fin 64) (h : j < (19 : Fin 64)) : uMat 19 j = 0 := by
  rw [uRowBridge19, upperNat19 j h]
  rfl

theorem lDiag19 : lMat 19 19 = 1 := by
  rw [lRowBridge19]
  change (lRow19[19]! : F) = 1
  rw [lDiagNat19]
  rfl

theorem uDiag19 : uMat 19 19 = d19 := by
  rw [uRowBridge19]
  change (uRow19[19]! : F) = d19
  rw [uDiagNat19]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
