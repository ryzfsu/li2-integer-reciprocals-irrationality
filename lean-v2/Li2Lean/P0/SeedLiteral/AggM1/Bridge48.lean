/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check48

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge48 (j : Fin 64) : lMat 48 j = (lRow48[j.val]! : F) := by rfl

theorem uRowBridge48 (j : Fin 64) : uMat 48 j = (uRow48[j.val]! : F) := by rfl

theorem lowerRow48 (j : Fin 64) (h : (48 : Fin 64) < j) : lMat 48 j = 0 := by
  rw [lRowBridge48, lowerNat48 j h]
  rfl

theorem upperRow48 (j : Fin 64) (h : j < (48 : Fin 64)) : uMat 48 j = 0 := by
  rw [uRowBridge48, upperNat48 j h]
  rfl

theorem lDiag48 : lMat 48 48 = 1 := by
  rw [lRowBridge48]
  change (lRow48[48]! : F) = 1
  rw [lDiagNat48]
  rfl

theorem uDiag48 : uMat 48 48 = d48 := by
  rw [uRowBridge48]
  change (uRow48[48]! : F) = d48
  rw [uDiagNat48]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
