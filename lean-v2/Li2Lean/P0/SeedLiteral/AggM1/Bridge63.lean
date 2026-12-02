/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check63

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge63 (j : Fin 64) : lMat 63 j = (lRow63[j.val]! : F) := by rfl

theorem uRowBridge63 (j : Fin 64) : uMat 63 j = (uRow63[j.val]! : F) := by rfl

theorem lowerRow63 (j : Fin 64) (h : (63 : Fin 64) < j) : lMat 63 j = 0 := by
  rw [lRowBridge63, lowerNat63 j h]
  rfl

theorem upperRow63 (j : Fin 64) (h : j < (63 : Fin 64)) : uMat 63 j = 0 := by
  rw [uRowBridge63, upperNat63 j h]
  rfl

theorem lDiag63 : lMat 63 63 = 1 := by
  rw [lRowBridge63]
  change (lRow63[63]! : F) = 1
  rw [lDiagNat63]
  rfl

theorem uDiag63 : uMat 63 63 = d63 := by
  rw [uRowBridge63]
  change (uRow63[63]! : F) = d63
  rw [uDiagNat63]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
