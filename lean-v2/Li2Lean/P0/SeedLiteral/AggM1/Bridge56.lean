/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check56

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge56 (j : Fin 64) : lMat 56 j = (lRow56[j.val]! : F) := by rfl

theorem uRowBridge56 (j : Fin 64) : uMat 56 j = (uRow56[j.val]! : F) := by rfl

theorem lowerRow56 (j : Fin 64) (h : (56 : Fin 64) < j) : lMat 56 j = 0 := by
  rw [lRowBridge56, lowerNat56 j h]
  rfl

theorem upperRow56 (j : Fin 64) (h : j < (56 : Fin 64)) : uMat 56 j = 0 := by
  rw [uRowBridge56, upperNat56 j h]
  rfl

theorem lDiag56 : lMat 56 56 = 1 := by
  rw [lRowBridge56]
  change (lRow56[56]! : F) = 1
  rw [lDiagNat56]
  rfl

theorem uDiag56 : uMat 56 56 = d56 := by
  rw [uRowBridge56]
  change (uRow56[56]! : F) = d56
  rw [uDiagNat56]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
