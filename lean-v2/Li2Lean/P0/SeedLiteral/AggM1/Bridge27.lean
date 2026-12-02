/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check27

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge27 (j : Fin 64) : lMat 27 j = (lRow27[j.val]! : F) := by rfl

theorem uRowBridge27 (j : Fin 64) : uMat 27 j = (uRow27[j.val]! : F) := by rfl

theorem lowerRow27 (j : Fin 64) (h : (27 : Fin 64) < j) : lMat 27 j = 0 := by
  rw [lRowBridge27, lowerNat27 j h]
  rfl

theorem upperRow27 (j : Fin 64) (h : j < (27 : Fin 64)) : uMat 27 j = 0 := by
  rw [uRowBridge27, upperNat27 j h]
  rfl

theorem lDiag27 : lMat 27 27 = 1 := by
  rw [lRowBridge27]
  change (lRow27[27]! : F) = 1
  rw [lDiagNat27]
  rfl

theorem uDiag27 : uMat 27 27 = d27 := by
  rw [uRowBridge27]
  change (uRow27[27]! : F) = d27
  rw [uDiagNat27]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
