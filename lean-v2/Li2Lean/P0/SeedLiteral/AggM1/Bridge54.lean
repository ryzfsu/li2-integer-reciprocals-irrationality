/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check54

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge54 (j : Fin 64) : lMat 54 j = (lRow54[j.val]! : F) := by rfl

theorem uRowBridge54 (j : Fin 64) : uMat 54 j = (uRow54[j.val]! : F) := by rfl

theorem lowerRow54 (j : Fin 64) (h : (54 : Fin 64) < j) : lMat 54 j = 0 := by
  rw [lRowBridge54, lowerNat54 j h]
  rfl

theorem upperRow54 (j : Fin 64) (h : j < (54 : Fin 64)) : uMat 54 j = 0 := by
  rw [uRowBridge54, upperNat54 j h]
  rfl

theorem lDiag54 : lMat 54 54 = 1 := by
  rw [lRowBridge54]
  change (lRow54[54]! : F) = 1
  rw [lDiagNat54]
  rfl

theorem uDiag54 : uMat 54 54 = d54 := by
  rw [uRowBridge54]
  change (uRow54[54]! : F) = d54
  rw [uDiagNat54]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
