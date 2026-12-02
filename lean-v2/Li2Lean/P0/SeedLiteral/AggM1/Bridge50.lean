/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check50

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge50 (j : Fin 64) : lMat 50 j = (lRow50[j.val]! : F) := by rfl

theorem uRowBridge50 (j : Fin 64) : uMat 50 j = (uRow50[j.val]! : F) := by rfl

theorem lowerRow50 (j : Fin 64) (h : (50 : Fin 64) < j) : lMat 50 j = 0 := by
  rw [lRowBridge50, lowerNat50 j h]
  rfl

theorem upperRow50 (j : Fin 64) (h : j < (50 : Fin 64)) : uMat 50 j = 0 := by
  rw [uRowBridge50, upperNat50 j h]
  rfl

theorem lDiag50 : lMat 50 50 = 1 := by
  rw [lRowBridge50]
  change (lRow50[50]! : F) = 1
  rw [lDiagNat50]
  rfl

theorem uDiag50 : uMat 50 50 = d50 := by
  rw [uRowBridge50]
  change (uRow50[50]! : F) = d50
  rw [uDiagNat50]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
