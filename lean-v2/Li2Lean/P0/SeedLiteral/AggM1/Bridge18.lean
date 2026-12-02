/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check18

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge18 (j : Fin 64) : lMat 18 j = (lRow18[j.val]! : F) := by rfl

theorem uRowBridge18 (j : Fin 64) : uMat 18 j = (uRow18[j.val]! : F) := by rfl

theorem lowerRow18 (j : Fin 64) (h : (18 : Fin 64) < j) : lMat 18 j = 0 := by
  rw [lRowBridge18, lowerNat18 j h]
  rfl

theorem upperRow18 (j : Fin 64) (h : j < (18 : Fin 64)) : uMat 18 j = 0 := by
  rw [uRowBridge18, upperNat18 j h]
  rfl

theorem lDiag18 : lMat 18 18 = 1 := by
  rw [lRowBridge18]
  change (lRow18[18]! : F) = 1
  rw [lDiagNat18]
  rfl

theorem uDiag18 : uMat 18 18 = d18 := by
  rw [uRowBridge18]
  change (uRow18[18]! : F) = d18
  rw [uDiagNat18]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
