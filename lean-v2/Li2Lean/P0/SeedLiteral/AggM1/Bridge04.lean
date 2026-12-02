/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check04

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge04 (j : Fin 64) : lMat 4 j = (lRow04[j.val]! : F) := by rfl

theorem uRowBridge04 (j : Fin 64) : uMat 4 j = (uRow04[j.val]! : F) := by rfl

theorem lowerRow04 (j : Fin 64) (h : (4 : Fin 64) < j) : lMat 4 j = 0 := by
  rw [lRowBridge04, lowerNat04 j h]
  rfl

theorem upperRow04 (j : Fin 64) (h : j < (4 : Fin 64)) : uMat 4 j = 0 := by
  rw [uRowBridge04, upperNat04 j h]
  rfl

theorem lDiag04 : lMat 4 4 = 1 := by
  rw [lRowBridge04]
  change (lRow04[4]! : F) = 1
  rw [lDiagNat04]
  rfl

theorem uDiag04 : uMat 4 4 = d04 := by
  rw [uRowBridge04]
  change (uRow04[4]! : F) = d04
  rw [uDiagNat04]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
