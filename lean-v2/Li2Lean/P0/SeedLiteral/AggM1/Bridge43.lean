/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check43

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge43 (j : Fin 64) : lMat 43 j = (lRow43[j.val]! : F) := by rfl

theorem uRowBridge43 (j : Fin 64) : uMat 43 j = (uRow43[j.val]! : F) := by rfl

theorem lowerRow43 (j : Fin 64) (h : (43 : Fin 64) < j) : lMat 43 j = 0 := by
  rw [lRowBridge43, lowerNat43 j h]
  rfl

theorem upperRow43 (j : Fin 64) (h : j < (43 : Fin 64)) : uMat 43 j = 0 := by
  rw [uRowBridge43, upperNat43 j h]
  rfl

theorem lDiag43 : lMat 43 43 = 1 := by
  rw [lRowBridge43]
  change (lRow43[43]! : F) = 1
  rw [lDiagNat43]
  rfl

theorem uDiag43 : uMat 43 43 = d43 := by
  rw [uRowBridge43]
  change (uRow43[43]! : F) = d43
  rw [uDiagNat43]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
