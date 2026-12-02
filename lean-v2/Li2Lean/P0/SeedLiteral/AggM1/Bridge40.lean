/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check40

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge40 (j : Fin 64) : lMat 40 j = (lRow40[j.val]! : F) := by rfl

theorem uRowBridge40 (j : Fin 64) : uMat 40 j = (uRow40[j.val]! : F) := by rfl

theorem lowerRow40 (j : Fin 64) (h : (40 : Fin 64) < j) : lMat 40 j = 0 := by
  rw [lRowBridge40, lowerNat40 j h]
  rfl

theorem upperRow40 (j : Fin 64) (h : j < (40 : Fin 64)) : uMat 40 j = 0 := by
  rw [uRowBridge40, upperNat40 j h]
  rfl

theorem lDiag40 : lMat 40 40 = 1 := by
  rw [lRowBridge40]
  change (lRow40[40]! : F) = 1
  rw [lDiagNat40]
  rfl

theorem uDiag40 : uMat 40 40 = d40 := by
  rw [uRowBridge40]
  change (uRow40[40]! : F) = d40
  rw [uDiagNat40]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
