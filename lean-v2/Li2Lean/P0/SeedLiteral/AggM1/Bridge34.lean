/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check34

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge34 (j : Fin 64) : lMat 34 j = (lRow34[j.val]! : F) := by rfl

theorem uRowBridge34 (j : Fin 64) : uMat 34 j = (uRow34[j.val]! : F) := by rfl

theorem lowerRow34 (j : Fin 64) (h : (34 : Fin 64) < j) : lMat 34 j = 0 := by
  rw [lRowBridge34, lowerNat34 j h]
  rfl

theorem upperRow34 (j : Fin 64) (h : j < (34 : Fin 64)) : uMat 34 j = 0 := by
  rw [uRowBridge34, upperNat34 j h]
  rfl

theorem lDiag34 : lMat 34 34 = 1 := by
  rw [lRowBridge34]
  change (lRow34[34]! : F) = 1
  rw [lDiagNat34]
  rfl

theorem uDiag34 : uMat 34 34 = d34 := by
  rw [uRowBridge34]
  change (uRow34[34]! : F) = d34
  rw [uDiagNat34]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
