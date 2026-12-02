/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check17

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge17 (j : Fin 64) : lMat 17 j = (lRow17[j.val]! : F) := by rfl

theorem uRowBridge17 (j : Fin 64) : uMat 17 j = (uRow17[j.val]! : F) := by rfl

theorem lowerRow17 (j : Fin 64) (h : (17 : Fin 64) < j) : lMat 17 j = 0 := by
  rw [lRowBridge17, lowerNat17 j h]
  rfl

theorem upperRow17 (j : Fin 64) (h : j < (17 : Fin 64)) : uMat 17 j = 0 := by
  rw [uRowBridge17, upperNat17 j h]
  rfl

theorem lDiag17 : lMat 17 17 = 1 := by
  rw [lRowBridge17]
  change (lRow17[17]! : F) = 1
  rw [lDiagNat17]
  rfl

theorem uDiag17 : uMat 17 17 = d17 := by
  rw [uRowBridge17]
  change (uRow17[17]! : F) = d17
  rw [uDiagNat17]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
