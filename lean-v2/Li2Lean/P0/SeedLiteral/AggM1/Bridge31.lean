/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check31

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge31 (j : Fin 64) : lMat 31 j = (lRow31[j.val]! : F) := by rfl

theorem uRowBridge31 (j : Fin 64) : uMat 31 j = (uRow31[j.val]! : F) := by rfl

theorem lowerRow31 (j : Fin 64) (h : (31 : Fin 64) < j) : lMat 31 j = 0 := by
  rw [lRowBridge31, lowerNat31 j h]
  rfl

theorem upperRow31 (j : Fin 64) (h : j < (31 : Fin 64)) : uMat 31 j = 0 := by
  rw [uRowBridge31, upperNat31 j h]
  rfl

theorem lDiag31 : lMat 31 31 = 1 := by
  rw [lRowBridge31]
  change (lRow31[31]! : F) = 1
  rw [lDiagNat31]
  rfl

theorem uDiag31 : uMat 31 31 = d31 := by
  rw [uRowBridge31]
  change (uRow31[31]! : F) = d31
  rw [uDiagNat31]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
