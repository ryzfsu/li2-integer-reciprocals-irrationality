/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check05

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge05 (j : Fin 64) : lMat 5 j = (lRow05[j.val]! : F) := by rfl

theorem uRowBridge05 (j : Fin 64) : uMat 5 j = (uRow05[j.val]! : F) := by rfl

theorem lowerRow05 (j : Fin 64) (h : (5 : Fin 64) < j) : lMat 5 j = 0 := by
  rw [lRowBridge05, lowerNat05 j h]
  rfl

theorem upperRow05 (j : Fin 64) (h : j < (5 : Fin 64)) : uMat 5 j = 0 := by
  rw [uRowBridge05, upperNat05 j h]
  rfl

theorem lDiag05 : lMat 5 5 = 1 := by
  rw [lRowBridge05]
  change (lRow05[5]! : F) = 1
  rw [lDiagNat05]
  rfl

theorem uDiag05 : uMat 5 5 = d05 := by
  rw [uRowBridge05]
  change (uRow05[5]! : F) = d05
  rw [uDiagNat05]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
