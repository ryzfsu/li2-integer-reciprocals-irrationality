/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check60

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge60 (j : Fin 64) : lMat 60 j = (lRow60[j.val]! : F) := by rfl

theorem uRowBridge60 (j : Fin 64) : uMat 60 j = (uRow60[j.val]! : F) := by rfl

theorem lowerRow60 (j : Fin 64) (h : (60 : Fin 64) < j) : lMat 60 j = 0 := by
  rw [lRowBridge60, lowerNat60 j h]
  rfl

theorem upperRow60 (j : Fin 64) (h : j < (60 : Fin 64)) : uMat 60 j = 0 := by
  rw [uRowBridge60, upperNat60 j h]
  rfl

theorem lDiag60 : lMat 60 60 = 1 := by
  rw [lRowBridge60]
  change (lRow60[60]! : F) = 1
  rw [lDiagNat60]
  rfl

theorem uDiag60 : uMat 60 60 = d60 := by
  rw [uRowBridge60]
  change (uRow60[60]! : F) = d60
  rw [uDiagNat60]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
