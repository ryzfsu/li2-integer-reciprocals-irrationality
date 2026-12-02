/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check41

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge41 (j : Fin 64) : lMat 41 j = (lRow41[j.val]! : F) := by rfl

theorem uRowBridge41 (j : Fin 64) : uMat 41 j = (uRow41[j.val]! : F) := by rfl

theorem lowerRow41 (j : Fin 64) (h : (41 : Fin 64) < j) : lMat 41 j = 0 := by
  rw [lRowBridge41, lowerNat41 j h]
  rfl

theorem upperRow41 (j : Fin 64) (h : j < (41 : Fin 64)) : uMat 41 j = 0 := by
  rw [uRowBridge41, upperNat41 j h]
  rfl

theorem lDiag41 : lMat 41 41 = 1 := by
  rw [lRowBridge41]
  change (lRow41[41]! : F) = 1
  rw [lDiagNat41]
  rfl

theorem uDiag41 : uMat 41 41 = d41 := by
  rw [uRowBridge41]
  change (uRow41[41]! : F) = d41
  rw [uDiagNat41]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
