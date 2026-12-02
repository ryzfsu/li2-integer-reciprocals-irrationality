/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.Factors
public import Li2Lean.P0.SeedLiteral.AggM1.State
public import Li2Lean.P0.SeedLiteral.AggM1.Check01

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem lRowBridge01 (j : Fin 64) : lMat 1 j = (lRow01[j.val]! : F) := by rfl

theorem uRowBridge01 (j : Fin 64) : uMat 1 j = (uRow01[j.val]! : F) := by rfl

theorem lowerRow01 (j : Fin 64) (h : (1 : Fin 64) < j) : lMat 1 j = 0 := by
  rw [lRowBridge01, lowerNat01 j h]
  rfl

theorem upperRow01 (j : Fin 64) (h : j < (1 : Fin 64)) : uMat 1 j = 0 := by
  rw [uRowBridge01, upperNat01 j h]
  rfl

theorem lDiag01 : lMat 1 1 = 1 := by
  rw [lRowBridge01]
  change (lRow01[1]! : F) = 1
  rw [lDiagNat01]
  rfl

theorem uDiag01 : uMat 1 1 = d01 := by
  rw [uRowBridge01]
  change (uRow01[1]! : F) = d01
  rw [uDiagNat01]
  rfl

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
