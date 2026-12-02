/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check09

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge09 (j : Fin 64) : lMat 9 j = (lRow09[j.val]! : F) := by rfl

theorem uRowBridge09 (j : Fin 64) : uMat 9 j = (uRow09[j.val]! : F) := by rfl

theorem lowerRow09 (j : Fin 64) (h : (9 : Fin 64) < j) : lMat 9 j = 0 := by
  rw [lRowBridge09, lowerNat09 j h]
  rfl

theorem upperRow09 (j : Fin 64) (h : j < (9 : Fin 64)) : uMat 9 j = 0 := by
  rw [uRowBridge09, upperNat09 j h]
  rfl

theorem lDiag09 : lMat 9 9 = 1 := by
  rw [lRowBridge09]
  change (lRow09[9]! : F) = 1
  rw [lDiagNat09]
  rfl

theorem uDiag09 : uMat 9 9 = d09 := by
  rw [uRowBridge09]
  change (uRow09[9]! : F) = d09
  rw [uDiagNat09]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
