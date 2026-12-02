/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check38

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge38 (j : Fin 64) : lMat 38 j = (lRow38[j.val]! : F) := by rfl

theorem uRowBridge38 (j : Fin 64) : uMat 38 j = (uRow38[j.val]! : F) := by rfl

theorem lowerRow38 (j : Fin 64) (h : (38 : Fin 64) < j) : lMat 38 j = 0 := by
  rw [lRowBridge38, lowerNat38 j h]
  rfl

theorem upperRow38 (j : Fin 64) (h : j < (38 : Fin 64)) : uMat 38 j = 0 := by
  rw [uRowBridge38, upperNat38 j h]
  rfl

theorem lDiag38 : lMat 38 38 = 1 := by
  rw [lRowBridge38]
  change (lRow38[38]! : F) = 1
  rw [lDiagNat38]
  rfl

theorem uDiag38 : uMat 38 38 = d38 := by
  rw [uRowBridge38]
  change (uRow38[38]! : F) = d38
  rw [uDiagNat38]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
