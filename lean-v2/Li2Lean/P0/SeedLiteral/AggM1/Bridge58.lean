/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check58

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge58 (j : Fin 64) : lMat 58 j = (lRow58[j.val]! : F) := by rfl

theorem uRowBridge58 (j : Fin 64) : uMat 58 j = (uRow58[j.val]! : F) := by rfl

theorem lowerRow58 (j : Fin 64) (h : (58 : Fin 64) < j) : lMat 58 j = 0 := by
  rw [lRowBridge58, lowerNat58 j h]
  rfl

theorem upperRow58 (j : Fin 64) (h : j < (58 : Fin 64)) : uMat 58 j = 0 := by
  rw [uRowBridge58, upperNat58 j h]
  rfl

theorem lDiag58 : lMat 58 58 = 1 := by
  rw [lRowBridge58]
  change (lRow58[58]! : F) = 1
  rw [lDiagNat58]
  rfl

theorem uDiag58 : uMat 58 58 = d58 := by
  rw [uRowBridge58]
  change (uRow58[58]! : F) = d58
  rw [uDiagNat58]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
