/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check61

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge61 (j : Fin 64) : lMat 61 j = (lRow61[j.val]! : F) := by rfl

theorem uRowBridge61 (j : Fin 64) : uMat 61 j = (uRow61[j.val]! : F) := by rfl

theorem lowerRow61 (j : Fin 64) (h : (61 : Fin 64) < j) : lMat 61 j = 0 := by
  rw [lRowBridge61, lowerNat61 j h]
  rfl

theorem upperRow61 (j : Fin 64) (h : j < (61 : Fin 64)) : uMat 61 j = 0 := by
  rw [uRowBridge61, upperNat61 j h]
  rfl

theorem lDiag61 : lMat 61 61 = 1 := by
  rw [lRowBridge61]
  change (lRow61[61]! : F) = 1
  rw [lDiagNat61]
  rfl

theorem uDiag61 : uMat 61 61 = d61 := by
  rw [uRowBridge61]
  change (uRow61[61]! : F) = d61
  rw [uDiagNat61]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
