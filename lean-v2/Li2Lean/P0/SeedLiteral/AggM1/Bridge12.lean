/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check12

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge12 (j : Fin 64) : lMat 12 j = (lRow12[j.val]! : F) := by rfl

theorem uRowBridge12 (j : Fin 64) : uMat 12 j = (uRow12[j.val]! : F) := by rfl

theorem lowerRow12 (j : Fin 64) (h : (12 : Fin 64) < j) : lMat 12 j = 0 := by
  rw [lRowBridge12, lowerNat12 j h]
  rfl

theorem upperRow12 (j : Fin 64) (h : j < (12 : Fin 64)) : uMat 12 j = 0 := by
  rw [uRowBridge12, upperNat12 j h]
  rfl

theorem lDiag12 : lMat 12 12 = 1 := by
  rw [lRowBridge12]
  change (lRow12[12]! : F) = 1
  rw [lDiagNat12]
  rfl

theorem uDiag12 : uMat 12 12 = d12 := by
  rw [uRowBridge12]
  change (uRow12[12]! : F) = d12
  rw [uDiagNat12]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
