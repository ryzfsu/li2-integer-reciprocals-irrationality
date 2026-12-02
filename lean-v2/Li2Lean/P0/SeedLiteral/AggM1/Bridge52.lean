/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check52

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge52 (j : Fin 64) : lMat 52 j = (lRow52[j.val]! : F) := by rfl

theorem uRowBridge52 (j : Fin 64) : uMat 52 j = (uRow52[j.val]! : F) := by rfl

theorem lowerRow52 (j : Fin 64) (h : (52 : Fin 64) < j) : lMat 52 j = 0 := by
  rw [lRowBridge52, lowerNat52 j h]
  rfl

theorem upperRow52 (j : Fin 64) (h : j < (52 : Fin 64)) : uMat 52 j = 0 := by
  rw [uRowBridge52, upperNat52 j h]
  rfl

theorem lDiag52 : lMat 52 52 = 1 := by
  rw [lRowBridge52]
  change (lRow52[52]! : F) = 1
  rw [lDiagNat52]
  rfl

theorem uDiag52 : uMat 52 52 = d52 := by
  rw [uRowBridge52]
  change (uRow52[52]! : F) = d52
  rw [uDiagNat52]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
