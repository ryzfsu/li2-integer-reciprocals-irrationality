/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check06

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge06 (j : Fin 64) : lMat 6 j = (lRow06[j.val]! : F) := by rfl

theorem uRowBridge06 (j : Fin 64) : uMat 6 j = (uRow06[j.val]! : F) := by rfl

theorem lowerRow06 (j : Fin 64) (h : (6 : Fin 64) < j) : lMat 6 j = 0 := by
  rw [lRowBridge06, lowerNat06 j h]
  rfl

theorem upperRow06 (j : Fin 64) (h : j < (6 : Fin 64)) : uMat 6 j = 0 := by
  rw [uRowBridge06, upperNat06 j h]
  rfl

theorem lDiag06 : lMat 6 6 = 1 := by
  rw [lRowBridge06]
  change (lRow06[6]! : F) = 1
  rw [lDiagNat06]
  rfl

theorem uDiag06 : uMat 6 6 = d06 := by
  rw [uRowBridge06]
  change (uRow06[6]! : F) = d06
  rw [uDiagNat06]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
