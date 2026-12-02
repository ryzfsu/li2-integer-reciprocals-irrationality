/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check35

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge35 (j : Fin 64) : lMat 35 j = (lRow35[j.val]! : F) := by rfl

theorem uRowBridge35 (j : Fin 64) : uMat 35 j = (uRow35[j.val]! : F) := by rfl

theorem lowerRow35 (j : Fin 64) (h : (35 : Fin 64) < j) : lMat 35 j = 0 := by
  rw [lRowBridge35, lowerNat35 j h]
  rfl

theorem upperRow35 (j : Fin 64) (h : j < (35 : Fin 64)) : uMat 35 j = 0 := by
  rw [uRowBridge35, upperNat35 j h]
  rfl

theorem lDiag35 : lMat 35 35 = 1 := by
  rw [lRowBridge35]
  change (lRow35[35]! : F) = 1
  rw [lDiagNat35]
  rfl

theorem uDiag35 : uMat 35 35 = d35 := by
  rw [uRowBridge35]
  change (uRow35[35]! : F) = d35
  rw [uDiagNat35]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
