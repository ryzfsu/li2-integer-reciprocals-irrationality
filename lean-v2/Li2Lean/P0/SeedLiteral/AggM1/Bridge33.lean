/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check33

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge33 (j : Fin 64) : lMat 33 j = (lRow33[j.val]! : F) := by rfl

theorem uRowBridge33 (j : Fin 64) : uMat 33 j = (uRow33[j.val]! : F) := by rfl

theorem lowerRow33 (j : Fin 64) (h : (33 : Fin 64) < j) : lMat 33 j = 0 := by
  rw [lRowBridge33, lowerNat33 j h]
  rfl

theorem upperRow33 (j : Fin 64) (h : j < (33 : Fin 64)) : uMat 33 j = 0 := by
  rw [uRowBridge33, upperNat33 j h]
  rfl

theorem lDiag33 : lMat 33 33 = 1 := by
  rw [lRowBridge33]
  change (lRow33[33]! : F) = 1
  rw [lDiagNat33]
  rfl

theorem uDiag33 : uMat 33 33 = d33 := by
  rw [uRowBridge33]
  change (uRow33[33]! : F) = d33
  rw [uDiagNat33]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
