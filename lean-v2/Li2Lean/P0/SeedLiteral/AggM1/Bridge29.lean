/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check29

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge29 (j : Fin 64) : lMat 29 j = (lRow29[j.val]! : F) := by rfl

theorem uRowBridge29 (j : Fin 64) : uMat 29 j = (uRow29[j.val]! : F) := by rfl

theorem lowerRow29 (j : Fin 64) (h : (29 : Fin 64) < j) : lMat 29 j = 0 := by
  rw [lRowBridge29, lowerNat29 j h]
  rfl

theorem upperRow29 (j : Fin 64) (h : j < (29 : Fin 64)) : uMat 29 j = 0 := by
  rw [uRowBridge29, upperNat29 j h]
  rfl

theorem lDiag29 : lMat 29 29 = 1 := by
  rw [lRowBridge29]
  change (lRow29[29]! : F) = 1
  rw [lDiagNat29]
  rfl

theorem uDiag29 : uMat 29 29 = d29 := by
  rw [uRowBridge29]
  change (uRow29[29]! : F) = d29
  rw [uDiagNat29]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
