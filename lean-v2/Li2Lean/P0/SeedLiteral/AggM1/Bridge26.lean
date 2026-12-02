/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check26

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge26 (j : Fin 64) : lMat 26 j = (lRow26[j.val]! : F) := by rfl

theorem uRowBridge26 (j : Fin 64) : uMat 26 j = (uRow26[j.val]! : F) := by rfl

theorem lowerRow26 (j : Fin 64) (h : (26 : Fin 64) < j) : lMat 26 j = 0 := by
  rw [lRowBridge26, lowerNat26 j h]
  rfl

theorem upperRow26 (j : Fin 64) (h : j < (26 : Fin 64)) : uMat 26 j = 0 := by
  rw [uRowBridge26, upperNat26 j h]
  rfl

theorem lDiag26 : lMat 26 26 = 1 := by
  rw [lRowBridge26]
  change (lRow26[26]! : F) = 1
  rw [lDiagNat26]
  rfl

theorem uDiag26 : uMat 26 26 = d26 := by
  rw [uRowBridge26]
  change (uRow26[26]! : F) = d26
  rw [uDiagNat26]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
