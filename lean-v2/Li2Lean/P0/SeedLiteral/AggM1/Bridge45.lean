/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check45

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge45 (j : Fin 64) : lMat 45 j = (lRow45[j.val]! : F) := by rfl

theorem uRowBridge45 (j : Fin 64) : uMat 45 j = (uRow45[j.val]! : F) := by rfl

theorem lowerRow45 (j : Fin 64) (h : (45 : Fin 64) < j) : lMat 45 j = 0 := by
  rw [lRowBridge45, lowerNat45 j h]
  rfl

theorem upperRow45 (j : Fin 64) (h : j < (45 : Fin 64)) : uMat 45 j = 0 := by
  rw [uRowBridge45, upperNat45 j h]
  rfl

theorem lDiag45 : lMat 45 45 = 1 := by
  rw [lRowBridge45]
  change (lRow45[45]! : F) = 1
  rw [lDiagNat45]
  rfl

theorem uDiag45 : uMat 45 45 = d45 := by
  rw [uRowBridge45]
  change (uRow45[45]! : F) = d45
  rw [uDiagNat45]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
