/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check32

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge32 (j : Fin 64) : lMat 32 j = (lRow32[j.val]! : F) := by rfl

theorem uRowBridge32 (j : Fin 64) : uMat 32 j = (uRow32[j.val]! : F) := by rfl

theorem lowerRow32 (j : Fin 64) (h : (32 : Fin 64) < j) : lMat 32 j = 0 := by
  rw [lRowBridge32, lowerNat32 j h]
  rfl

theorem upperRow32 (j : Fin 64) (h : j < (32 : Fin 64)) : uMat 32 j = 0 := by
  rw [uRowBridge32, upperNat32 j h]
  rfl

theorem lDiag32 : lMat 32 32 = 1 := by
  rw [lRowBridge32]
  change (lRow32[32]! : F) = 1
  rw [lDiagNat32]
  rfl

theorem uDiag32 : uMat 32 32 = d32 := by
  rw [uRowBridge32]
  change (uRow32[32]! : F) = d32
  rw [uDiagNat32]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
