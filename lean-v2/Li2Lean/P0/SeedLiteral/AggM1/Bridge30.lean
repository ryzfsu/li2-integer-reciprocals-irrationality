/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check30

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge30 (j : Fin 64) : lMat 30 j = (lRow30[j.val]! : F) := by rfl

theorem uRowBridge30 (j : Fin 64) : uMat 30 j = (uRow30[j.val]! : F) := by rfl

theorem lowerRow30 (j : Fin 64) (h : (30 : Fin 64) < j) : lMat 30 j = 0 := by
  rw [lRowBridge30, lowerNat30 j h]
  rfl

theorem upperRow30 (j : Fin 64) (h : j < (30 : Fin 64)) : uMat 30 j = 0 := by
  rw [uRowBridge30, upperNat30 j h]
  rfl

theorem lDiag30 : lMat 30 30 = 1 := by
  rw [lRowBridge30]
  change (lRow30[30]! : F) = 1
  rw [lDiagNat30]
  rfl

theorem uDiag30 : uMat 30 30 = d30 := by
  rw [uRowBridge30]
  change (uRow30[30]! : F) = d30
  rw [uDiagNat30]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
