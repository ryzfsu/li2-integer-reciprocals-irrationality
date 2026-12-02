/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check03

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge03 (j : Fin 64) : lMat 3 j = (lRow03[j.val]! : F) := by rfl

theorem uRowBridge03 (j : Fin 64) : uMat 3 j = (uRow03[j.val]! : F) := by rfl

theorem lowerRow03 (j : Fin 64) (h : (3 : Fin 64) < j) : lMat 3 j = 0 := by
  rw [lRowBridge03, lowerNat03 j h]
  rfl

theorem upperRow03 (j : Fin 64) (h : j < (3 : Fin 64)) : uMat 3 j = 0 := by
  rw [uRowBridge03, upperNat03 j h]
  rfl

theorem lDiag03 : lMat 3 3 = 1 := by
  rw [lRowBridge03]
  change (lRow03[3]! : F) = 1
  rw [lDiagNat03]
  rfl

theorem uDiag03 : uMat 3 3 = d03 := by
  rw [uRowBridge03]
  change (uRow03[3]! : F) = d03
  rw [uDiagNat03]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
