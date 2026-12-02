/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check51

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge51 (j : Fin 64) : lMat 51 j = (lRow51[j.val]! : F) := by rfl

theorem uRowBridge51 (j : Fin 64) : uMat 51 j = (uRow51[j.val]! : F) := by rfl

theorem lowerRow51 (j : Fin 64) (h : (51 : Fin 64) < j) : lMat 51 j = 0 := by
  rw [lRowBridge51, lowerNat51 j h]
  rfl

theorem upperRow51 (j : Fin 64) (h : j < (51 : Fin 64)) : uMat 51 j = 0 := by
  rw [uRowBridge51, upperNat51 j h]
  rfl

theorem lDiag51 : lMat 51 51 = 1 := by
  rw [lRowBridge51]
  change (lRow51[51]! : F) = 1
  rw [lDiagNat51]
  rfl

theorem uDiag51 : uMat 51 51 = d51 := by
  rw [uRowBridge51]
  change (uRow51[51]! : F) = d51
  rw [uDiagNat51]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
