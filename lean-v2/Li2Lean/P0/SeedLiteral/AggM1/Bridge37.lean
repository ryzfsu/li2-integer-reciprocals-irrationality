/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check37

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge37 (j : Fin 64) : lMat 37 j = (lRow37[j.val]! : F) := by rfl

theorem uRowBridge37 (j : Fin 64) : uMat 37 j = (uRow37[j.val]! : F) := by rfl

theorem lowerRow37 (j : Fin 64) (h : (37 : Fin 64) < j) : lMat 37 j = 0 := by
  rw [lRowBridge37, lowerNat37 j h]
  rfl

theorem upperRow37 (j : Fin 64) (h : j < (37 : Fin 64)) : uMat 37 j = 0 := by
  rw [uRowBridge37, upperNat37 j h]
  rfl

theorem lDiag37 : lMat 37 37 = 1 := by
  rw [lRowBridge37]
  change (lRow37[37]! : F) = 1
  rw [lDiagNat37]
  rfl

theorem uDiag37 : uMat 37 37 = d37 := by
  rw [uRowBridge37]
  change (uRow37[37]! : F) = d37
  rw [uDiagNat37]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
