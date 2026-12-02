/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check46

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge46 (j : Fin 64) : lMat 46 j = (lRow46[j.val]! : F) := by rfl

theorem uRowBridge46 (j : Fin 64) : uMat 46 j = (uRow46[j.val]! : F) := by rfl

theorem lowerRow46 (j : Fin 64) (h : (46 : Fin 64) < j) : lMat 46 j = 0 := by
  rw [lRowBridge46, lowerNat46 j h]
  rfl

theorem upperRow46 (j : Fin 64) (h : j < (46 : Fin 64)) : uMat 46 j = 0 := by
  rw [uRowBridge46, upperNat46 j h]
  rfl

theorem lDiag46 : lMat 46 46 = 1 := by
  rw [lRowBridge46]
  change (lRow46[46]! : F) = 1
  rw [lDiagNat46]
  rfl

theorem uDiag46 : uMat 46 46 = d46 := by
  rw [uRowBridge46]
  change (uRow46[46]! : F) = d46
  rw [uDiagNat46]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
