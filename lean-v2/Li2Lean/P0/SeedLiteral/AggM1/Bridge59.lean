/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check59

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge59 (j : Fin 64) : lMat 59 j = (lRow59[j.val]! : F) := by rfl

theorem uRowBridge59 (j : Fin 64) : uMat 59 j = (uRow59[j.val]! : F) := by rfl

theorem lowerRow59 (j : Fin 64) (h : (59 : Fin 64) < j) : lMat 59 j = 0 := by
  rw [lRowBridge59, lowerNat59 j h]
  rfl

theorem upperRow59 (j : Fin 64) (h : j < (59 : Fin 64)) : uMat 59 j = 0 := by
  rw [uRowBridge59, upperNat59 j h]
  rfl

theorem lDiag59 : lMat 59 59 = 1 := by
  rw [lRowBridge59]
  change (lRow59[59]! : F) = 1
  rw [lDiagNat59]
  rfl

theorem uDiag59 : uMat 59 59 = d59 := by
  rw [uRowBridge59]
  change (uRow59[59]! : F) = d59
  rw [uDiagNat59]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
