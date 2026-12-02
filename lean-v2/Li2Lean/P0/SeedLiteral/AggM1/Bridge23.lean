/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check23

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge23 (j : Fin 64) : lMat 23 j = (lRow23[j.val]! : F) := by rfl

theorem uRowBridge23 (j : Fin 64) : uMat 23 j = (uRow23[j.val]! : F) := by rfl

theorem lowerRow23 (j : Fin 64) (h : (23 : Fin 64) < j) : lMat 23 j = 0 := by
  rw [lRowBridge23, lowerNat23 j h]
  rfl

theorem upperRow23 (j : Fin 64) (h : j < (23 : Fin 64)) : uMat 23 j = 0 := by
  rw [uRowBridge23, upperNat23 j h]
  rfl

theorem lDiag23 : lMat 23 23 = 1 := by
  rw [lRowBridge23]
  change (lRow23[23]! : F) = 1
  rw [lDiagNat23]
  rfl

theorem uDiag23 : uMat 23 23 = d23 := by
  rw [uRowBridge23]
  change (uRow23[23]! : F) = d23
  rw [uDiagNat23]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
