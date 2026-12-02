/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check39

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge39 (j : Fin 64) : lMat 39 j = (lRow39[j.val]! : F) := by rfl

theorem uRowBridge39 (j : Fin 64) : uMat 39 j = (uRow39[j.val]! : F) := by rfl

theorem lowerRow39 (j : Fin 64) (h : (39 : Fin 64) < j) : lMat 39 j = 0 := by
  rw [lRowBridge39, lowerNat39 j h]
  rfl

theorem upperRow39 (j : Fin 64) (h : j < (39 : Fin 64)) : uMat 39 j = 0 := by
  rw [uRowBridge39, upperNat39 j h]
  rfl

theorem lDiag39 : lMat 39 39 = 1 := by
  rw [lRowBridge39]
  change (lRow39[39]! : F) = 1
  rw [lDiagNat39]
  rfl

theorem uDiag39 : uMat 39 39 = d39 := by
  rw [uRowBridge39]
  change (uRow39[39]! : F) = d39
  rw [uDiagNat39]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
