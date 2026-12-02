/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check07

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge07 (j : Fin 64) : lMat 7 j = (lRow07[j.val]! : F) := by rfl

theorem uRowBridge07 (j : Fin 64) : uMat 7 j = (uRow07[j.val]! : F) := by rfl

theorem lowerRow07 (j : Fin 64) (h : (7 : Fin 64) < j) : lMat 7 j = 0 := by
  rw [lRowBridge07, lowerNat07 j h]
  rfl

theorem upperRow07 (j : Fin 64) (h : j < (7 : Fin 64)) : uMat 7 j = 0 := by
  rw [uRowBridge07, upperNat07 j h]
  rfl

theorem lDiag07 : lMat 7 7 = 1 := by
  rw [lRowBridge07]
  change (lRow07[7]! : F) = 1
  rw [lDiagNat07]
  rfl

theorem uDiag07 : uMat 7 7 = d07 := by
  rw [uRowBridge07]
  change (uRow07[7]! : F) = d07
  rw [uDiagNat07]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
