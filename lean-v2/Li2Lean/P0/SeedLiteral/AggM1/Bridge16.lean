/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check16

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge16 (j : Fin 64) : lMat 16 j = (lRow16[j.val]! : F) := by rfl

theorem uRowBridge16 (j : Fin 64) : uMat 16 j = (uRow16[j.val]! : F) := by rfl

theorem lowerRow16 (j : Fin 64) (h : (16 : Fin 64) < j) : lMat 16 j = 0 := by
  rw [lRowBridge16, lowerNat16 j h]
  rfl

theorem upperRow16 (j : Fin 64) (h : j < (16 : Fin 64)) : uMat 16 j = 0 := by
  rw [uRowBridge16, upperNat16 j h]
  rfl

theorem lDiag16 : lMat 16 16 = 1 := by
  rw [lRowBridge16]
  change (lRow16[16]! : F) = 1
  rw [lDiagNat16]
  rfl

theorem uDiag16 : uMat 16 16 = d16 := by
  rw [uRowBridge16]
  change (uRow16[16]! : F) = d16
  rw [uDiagNat16]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
